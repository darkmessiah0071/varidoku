/* Varidoku board: draws any puzzle as SVG and reports pointer input. */
(function (root) {
  'use strict';
  const S = 64, NS = 'http://www.w3.org/2000/svg';
  const el = (t, a, parent, text) => { const e = document.createElementNS(NS, t); for (const k in a) if (a[k] !== undefined) e.setAttribute(k, a[k]); if (text !== undefined) e.textContent = text; if (parent) parent.appendChild(e); return e; };

  class Board {
    constructor(host, puzzle, opt) {
      this.p = puzzle; this.opt = opt || {}; this.m = VD.buildModel(puzzle); this.g = this.m.g;
      const g = this.g, out = puzzle.cons.some(c => ['sand', 'sky', 'lk'].includes(c.t)), pad = out ? 46 : 5; this.pad = pad;
      const W = g.C * S + pad * 2, H = g.R * S + pad * 2;
      this.svg = el('svg', { viewBox: `${-pad} ${-pad} ${W} ${H}`, class: 'board' + (g.R > 12 ? ' dense' : ''), role: 'application', tabindex: 0, 'aria-label': 'Sudoku grid. Use arrow keys to move and number keys to enter digits.' });
      this.L = {}; for (const k of ['paper', 'fill', 'hint', 'under', 'grid', 'over', 'notes', 'digits', 'sel']) this.L[k] = el('g', { class: 'l-' + k }, this.svg);
      host.replaceChildren(this.svg); this.static(); this.pointer();
    }
    xy(c) { const [r, q] = this.g.rc[c]; return [q * S, r * S]; }
    mid(c) { const [x, y] = this.xy(c); return [x + S / 2, y + S / 2]; }
    line(cells, cls) { return el('path', { d: 'M' + cells.map(c => this.mid(c).join(' ')).join('L'), class: cls }, this.L.under); }
    static() {
      const { g, m, p, L } = this, has = t => p.cons.some(c => c.t === t);
      this.fills = g.rc.map((_, c) => { const [x, y] = this.xy(c); el('rect', { x, y, width: S, height: S, class: 'cell' }, L.paper); return el('rect', { x, y, width: S, height: S, class: 'cf' }, L.fill); });
      if (has('windoku')) for (const h of m.houses) if (h.kind === 'window') { const [x, y] = this.xy(h.cells[0]); el('rect', { x, y, width: S * 3, height: S * 3, class: 'window' }, L.under); }
      if (has('disjoint')) g.rc.forEach(([r, c], i) => { if ((r % 3 + c % 3) % 2) { const [x, y] = this.xy(i); el('rect', { x, y, width: S, height: S, class: 'window soft' }, L.under); } });
      if (has('diag')) { const w = g.D * S; el('path', { d: `M0 0L${w} ${w}M${w} 0L0 ${w}`, class: 'diag' }, L.under); }
      // region borders
      const reg = new Array(g.n).fill(-1); m.houses.forEach((h, i) => { if (h.kind === 'box' || h.kind === 'region') h.cells.forEach(c => { reg[c] = i; }); });
      let thin = '', thick = '';
      g.rc.forEach(([r, c], i) => {
        const x = c * S, y = r * S, seg = [[g.idx(r, c + 1), `M${x + S} ${y}v${S}`], [g.idx(r + 1, c), `M${x} ${y + S}h${S}`]];
        for (const [q, d] of seg) if (q >= 0 && reg[q] === reg[i]) thin += d; else thick += d;
        if (g.idx(r, c - 1) < 0) thick += `M${x} ${y}v${S}`; if (g.idx(r - 1, c) < 0) thick += `M${x} ${y}h${S}`;
      });
      el('path', { d: thin, class: 'thin' }, L.grid); el('path', { d: thick, class: 'thick' }, L.grid);
      for (const con of p.cons) this.con(con);
    }
    con(con) {
      const { g, L } = this, c = con.c, edge = () => { const a = this.mid(c[0]), b = this.mid(c[1]); return [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2]; };
      switch (con.t) {
        case 'thermo': this.line(c, 'thermo'); { const [x, y] = this.mid(c[0]); el('circle', { cx: x, cy: y, r: 22, class: 'bulb' }, L.under); } break;
        case 'whisper': case 'dutch': case 'renban': case 'pal': this.line(c, 'ln ' + con.t); break;
        case 'between': this.line(c, 'ln between'); for (const k of [c[0], c[c.length - 1]]) { const [x, y] = this.mid(k); el('circle', { cx: x, cy: y, r: 25, class: 'ring' }, L.under); } break;
        case 'arrow': {
          const pts = c.map(k => this.mid(k)), [a, b] = pts, n = Math.hypot(b[0] - a[0], b[1] - a[1]), st = [a[0] + (b[0] - a[0]) / n * 25, a[1] + (b[1] - a[1]) / n * 25], z = pts[pts.length - 1], y = pts[pts.length - 2], th = Math.atan2(z[1] - y[1], z[0] - y[0]);
          const tip = q => [z[0] - 15 * Math.cos(th + q), z[1] - 15 * Math.sin(th + q)].join(' ');
          el('path', { d: 'M' + [st, ...pts.slice(1)].map(q => q.join(' ')).join('L') + `M${tip(0.6)}L${z.join(' ')}L${tip(-0.6)}`, class: 'arrow' }, L.under); el('circle', { cx: a[0], cy: a[1], r: 25, class: 'ring' }, L.under); break;
        }
        case 'odd': for (const k of c) { const [x, y] = this.mid(k); el('circle', { cx: x, cy: y, r: 23, class: 'parity' }, L.under); } break;
        case 'even': for (const k of c) { const [x, y] = this.mid(k); el('rect', { x: x - 21, y: y - 21, width: 42, height: 42, class: 'parity' }, L.under); } break;
        case 'cage': {
          const set = new Set(c), i = 6; let d = '';
          for (const k of c) {
            const [r, q] = g.rc[k], x = q * S, y = r * S, inn = (a, b) => set.has(g.idx(r + a, q + b));
            const ext = (n, dg) => n ? (dg ? -i : 0) : i; // run into the neighbour, or stop at the corner
            if (!inn(-1, 0)) d += `M${x + ext(inn(0, -1), inn(-1, -1))} ${y + i}H${x + S - ext(inn(0, 1), inn(-1, 1))}`;
            if (!inn(1, 0)) d += `M${x + ext(inn(0, -1), inn(1, -1))} ${y + S - i}H${x + S - ext(inn(0, 1), inn(1, 1))}`;
            if (!inn(0, -1)) d += `M${x + i} ${y + ext(inn(-1, 0), inn(-1, -1))}V${y + S - ext(inn(1, 0), inn(1, -1))}`;
            if (!inn(0, 1)) d += `M${x + S - i} ${y + ext(inn(-1, 0), inn(-1, 1))}V${y + S - ext(inn(1, 0), inn(1, 1))}`;
          }
          el('path', { d, class: 'cage' }, L.over);
          if (con.s) { const top = c.slice().sort((a, b) => a - b)[0], [x, y] = this.xy(top), t = String(con.s); el('rect', { x: x + 2, y: y + 1, width: 5 + t.length * 9, height: 17, class: 'tag' }, L.over); el('text', { x: x + 4, y: y + 15, class: 'cagesum' }, L.over, t); }
          break;
        }
        case 'kw': case 'kb': { const [x, y] = edge(); el('circle', { cx: x, cy: y, r: 7.5, class: con.t }, L.over); break; }
        case 'x': case 'v': { const [x, y] = edge(); el('rect', { x: x - 8, y: y - 10, width: 16, height: 20, class: 'tag' }, L.over); el('text', { x, y: y + 6.5, class: 'xv' }, L.over, con.t.toUpperCase()); break; }
        case 'gt': { const [x, y] = edge(), a = this.mid(c[0]), b = this.mid(c[1]), dx = Math.sign(b[0] - a[0]), dy = Math.sign(b[1] - a[1]); el('path', { d: `M${x + dx * 5 + dy * 7} ${y + dy * 5 + dx * 7}L${x - dx * 5} ${y - dy * 5}L${x + dx * 5 - dy * 7} ${y + dy * 5 - dx * 7}`, class: 'gt' }, L.over); break; }
        case 'quad': { const [x, y] = this.xy(c[3]), t = con.d.length > 2 ? [con.d.slice(0, 2).join(' '), con.d.slice(2).join(' ')] : [con.d.join(' ')]; el('circle', { cx: x, cy: y, r: 17, class: 'quad' }, L.over); t.forEach((s, i) => el('text', { x, y: y + (t.length > 1 ? -1 + i * 13 : 5), class: 'quadt' }, L.over, s)); break; }
        case 'sand': case 'sky': case 'lk': {
          const a = g.rc[c[0]], b = g.rc[c[1]], dr = b[0] - a[0], dc = b[1] - a[1], x = (a[1] - dc) * S + S / 2 + dc * 9, y = (a[0] - dr) * S + S / 2 + dr * 9;
          el('text', { x: x - (con.t === 'lk' ? dc * 7 : 0), y: y + 8 - (con.t === 'lk' ? dr * 7 : 0), class: 'outc' }, L.over, String(con.s));
          if (con.t === 'lk') { const th = Math.atan2(dr, dc), ex = x + dc * 21, ey = y + dr * 21, q = f => `${ex - 11 * Math.cos(th + f)} ${ey - 11 * Math.sin(th + f)}`; el('path', { d: `M${ex - dc * 13} ${ey - dr * 13}L${ex} ${ey}M${q(0.6)}L${ex} ${ey}L${q(-0.6)}`, class: 'lka' }, L.over); }
          break;
        }
      }
    }
    /* s: {val, givens, notes, center, color, sel:Set, bad:Set, hl:{peers,same}, hint} */
    draw(s) {
      const { g, m, L } = this, D = g.D, one = s.sel && s.sel.size === 1 ? [...s.sel][0] : -1, focus = one >= 0 ? s.val[one] : (s.lock || 0);
      this.fills.forEach((f, c) => {
        let k = 'cf'; if (s.color && s.color[c]) k += ' c' + s.color[c];
        if (s.peers && one >= 0 && c !== one && m.sees[one * m.n + c]) k += ' peer';
        if (s.same && focus && s.val[c] === focus) k += ' same';
        if (s.bad && s.bad.has(c)) k += ' bad';
        f.setAttribute('class', k);
      });
      L.notes.replaceChildren(); L.digits.replaceChildren(); L.sel.replaceChildren(); L.hint.replaceChildren();
      const per = D > 9 ? 4 : D <= 4 ? 2 : 3, rows = Math.ceil(D / per), top = this.p.cons.some(c => c.t === 'cage') ? 14 : 6, w = (S - 12) / per, h = (S - top - 6) / rows;
      for (let c = 0; c < g.n; c++) {
        const [x, y] = this.xy(c), v = s.val[c];
        if (v) { el('text', { x: x + S / 2, y: y + S / 2 + 16, class: 'd' + (s.givens[c] ? ' given' : '') + (s.wrong && s.wrong.has(c) ? ' wrong' : '') + (s.bad && s.bad.has(c) ? ' clash' : '') }, L.digits, VD.digit(v - 1)); continue; }
        const nt = s.notes ? s.notes[c] : 0; if (nt) for (let i = 0; i < D; i++) if (nt >> i & 1) el('text', { x: x + 6 + w * (i % per + 0.5), y: y + top + h * (Math.floor(i / per) + 0.5) + (per === 4 ? 4.5 : 6), class: 'n' + (per === 4 ? ' sm' : '') + (s.same && focus === i + 1 ? ' on' : '') + (s.hint && s.hint.elims.some(e => e[0] === c && e[1] >> i & 1) ? ' cut' : '') }, L.notes, VD.digit(i));
        const ce = s.center ? s.center[c] : 0; if (ce) { const t = VD.digits(ce).join(''); el('text', { x: x + S / 2, y: y + S / 2 + 6, class: 'ce', 'font-size': Math.min(19, 92 / t.length) }, L.notes, t); }
      }
      if (s.hint) {
        const cut = new Set(s.hint.elims.map(e => e[0]));
        for (const c of s.hint.cells) if (!cut.has(c)) { const [x, y] = this.xy(c); el('rect', { x, y, width: S, height: S, class: 'hc' }, L.hint); }
        for (const c of cut) { const [x, y] = this.xy(c); el('rect', { x, y, width: S, height: S, class: 'he' }, L.hint); }
        if (s.hint.place) { const [x, y] = this.xy(s.hint.place[0]); el('rect', { x, y, width: S, height: S, class: 'hp' }, L.hint); }
      }
      if (s.sel) for (const c of s.sel) { const [x, y] = this.xy(c), [r, q] = g.rc[c]; el('rect', { x, y, width: S, height: S, class: 'selbg' }, L.sel); let d = ''; const inn = (a, b) => { const k = g.idx(r + a, q + b); return k >= 0 && s.sel.has(k); }; if (!inn(-1, 0)) d += `M${x} ${y + 2}h${S}`; if (!inn(1, 0)) d += `M${x} ${y + S - 2}h${S}`; if (!inn(0, -1)) d += `M${x + 2} ${y}v${S}`; if (!inn(0, 1)) d += `M${x + S - 2} ${y}v${S}`; if (d) el('path', { d, class: 'seln' }, L.sel); }
      if (s.order && s.order.length > 1) { el('path', { d: 'M' + s.order.map(c => this.mid(c).join(' ')).join('L'), class: 'route' }, L.sel); }
    }
    at(ev, strict) {
      const mtx = this.svg.getScreenCTM(); if (!mtx) return -1; const pt = new DOMPoint(ev.clientX, ev.clientY).matrixTransform(mtx.inverse()), c = Math.floor(pt.x / S), r = Math.floor(pt.y / S);
      if (strict) { const fx = pt.x / S - c - 0.5, fy = pt.y / S - r - 0.5; if (Math.hypot(fx, fy) > 0.42) return -1; } // so diagonal drags don't clip neighbours
      return this.g.idx(r, c);
    }
    pointer() {
      const o = this.opt, s = this.svg; let on = false, last = -1;
      s.addEventListener('pointerdown', ev => { if (ev.button) return; const c = this.at(ev); if (c < 0) return; ev.preventDefault(); s.focus({ preventScroll: true }); on = true; last = c; try { s.setPointerCapture(ev.pointerId); } catch (e) { /* synthetic pointer */ } if (o.down) o.down(c, ev.shiftKey || ev.ctrlKey || ev.metaKey); });
      s.addEventListener('pointermove', ev => { if (!on) return; const c = this.at(ev, true); if (c >= 0 && c !== last) { last = c; if (o.drag) o.drag(c); } });
      const end = () => { if (on && o.up) o.up(); on = false; }; s.addEventListener('pointerup', end); s.addEventListener('pointercancel', end);
      s.addEventListener('dblclick', ev => { const c = this.at(ev); if (c >= 0 && o.dbl) o.dbl(c); });
    }
    wave(from) { const [r0, c0] = this.g.rc[from]; this.fills.forEach((f, c) => { const [r, q] = this.g.rc[c]; f.style.animationDelay = Math.hypot(r - r0, q - c0) * 55 + 'ms'; f.classList.add('win'); }); }
  }

  /* Little rule pictures used on the puzzle tiles. */
  const G = {
    classic: '<path d="M4 16h36M4 28h36M16 4v36M28 4v36"/>', mini4: '<path d="M4 22h36M22 4v36"/><path class="t" d="M13 4v36M31 4v36M4 13h36M4 31h36"/>', mini6: '<path d="M4 16h36M4 28h36M22 4v36"/>',
    jumbo12: '<path class="t" d="M10 4v36M16 4v36M28 4v36M34 4v36M4 10h36M4 22h36M4 34h36"/><path d="M22 4v36M4 16h36M4 28h36"/>', giant16: '<path class="t" d="M8.5 4v36M17.5 4v36M26.5 4v36M35.5 4v36M4 8.500h36M4 17.500h36M4 26.500h36M4 35.500h36"/><path d="M13 4v36M22 4v36M31 4v36M4 13h36M4 22h36M4 31h36"/>',
    samurai: '<g class="nof"><rect x="4" y="4" width="14" height="14"/><rect x="26" y="4" width="14" height="14"/><rect x="4" y="26" width="14" height="14"/><rect x="26" y="26" width="14" height="14"/><rect class="a" x="14" y="14" width="16" height="16"/></g>',
    jigsaw: '<path d="M16 4v8h8v10h-8v6h12v12M4 22h12M24 12h16M28 28h12"/>', diagonal: '<path class="a" d="M4 4l36 36M40 4L4 40"/>', windoku: '<g class="af"><rect x="8" y="8" width="12" height="12"/><rect x="24" y="8" width="12" height="12"/><rect x="8" y="24" width="12" height="12"/><rect x="24" y="24" width="12" height="12"/></g>',
    disjoint: '<path class="t" d="M16 4v36M28 4v36M4 16h36M4 28h36"/><g class="af"><rect x="8" y="8" width="4" height="4"/><rect x="20" y="8" width="4" height="4"/><rect x="32" y="8" width="4" height="4"/><rect x="8" y="20" width="4" height="4"/><rect x="20" y="20" width="4" height="4"/><rect x="32" y="20" width="4" height="4"/><rect x="8" y="32" width="4" height="4"/><rect x="20" y="32" width="4" height="4"/><rect x="32" y="32" width="4" height="4"/></g>',
    antiknight: '<path class="a" d="M12 34V12h16"/><circle class="af" cx="12" cy="34" r="4"/><circle class="af" cx="30" cy="12" r="4"/>', antiking: '<g class="t"><path d="M16 4v36M28 4v36M4 16h36M4 28h36"/></g><rect class="af" x="16" y="16" width="12" height="12"/><path class="a" d="M10 10l5 5M34 10l-5 5M10 34l5-5M34 34l-5-5"/>', nonconsecutive: '<text x="13" y="29">4</text><text x="31" y="29">5</text><path class="a" d="M10 38L34 6"/>',
    killer: '<path class="a dash" d="M9 9h26v14H22v12H9z"/><text class="s" x="16" y="20">12</text>', arrow: '<circle class="a" cx="12" cy="32" r="6"/><path class="a" d="M16.5 27.500L34 10M25 10h9v9"/>', littlekiller: '<text class="s" x="11" y="15">27</text><path class="a" d="M17 17l18 18M25 35h10V25"/>', sandwich: '<text x="9" y="29">1</text><text x="35" y="29">9</text><path class="a" d="M16 18h12M16 24h12M16 30h12"/>', skyscraper: '<path class="af" d="M8 36V24h7v12zM18 36V14h7v22zM28 36V7h7v29z"/>',
    xv: '<path class="a" d="M8 14l12 16M20 14L8 30M24 14l6 16 6-16"/>', kropki: '<circle class="a" cx="14" cy="22" r="6"/><circle class="af" cx="31" cy="22" r="6.5"/>', greater: '<path class="a" d="M14 10l16 12-16 12"/>', evenodd: '<circle class="af" cx="14" cy="22" r="8"/><rect class="af" x="25" y="14.5" width="15" height="15"/>', quadruple: '<path class="t" d="M22 4v36M4 22h36"/><circle class="a bg" cx="22" cy="22" r="10"/><text class="s" x="22" y="26">38</text>',
    thermo: '<path class="k" d="M12 32V12h20"/><circle class="af" cx="12" cy="32" r="7"/>', whispers: '<path class="k" style="stroke:var(--whisper)" d="M8 32l8-18 10 16 10-18"/>', dutch: '<path class="k" style="stroke:var(--dutch)" d="M8 30l9-14 9 14 10-14"/>', renban: '<path class="k" style="stroke:var(--renban)" d="M9 33V21h12V10h14"/>', palindrome: '<path class="k" style="stroke:var(--pal)" d="M8 14l14 14 14-14"/>', between: '<circle class="a" cx="10" cy="32" r="5.5"/><circle class="a" cx="34" cy="12" r="5.5"/><path class="a" d="M14 28L30 16"/>',
    fusion: '<circle class="a" cx="17" cy="22" r="11"/><circle class="a" cx="27" cy="22" r="11"/>', custom: '<path class="a" d="M8 36l3-9L30 8l6 6-19 19z"/>'
  };
  root.Board = Board; root.glyph = id => `<svg viewBox="0 0 44 44" class="glyph" aria-hidden="true"><rect class="f" x="4" y="4" width="36" height="36" rx="3"/>${G[id] || G.custom}</svg>`;
})(self);
