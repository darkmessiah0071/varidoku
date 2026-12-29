/* Varidoku engine
 * Geometry-agnostic sudoku engine: variants, generator, logic solver, hints.
 * Runs in a Worker, a page or Node. No network, no dependencies.
 *
 * Core guarantee: a generated puzzle is only accepted if the logic solver finishes it.
 * Every deduction is sound, so that also proves the solution is unique.
 */
(function (root) {
  'use strict';

  /* ---------- helpers ---------- */
  const POP = new Uint8Array(65536);
  for (let i = 1; i < 65536; i++) POP[i] = POP[i >> 1] + (i & 1);
  const lowBit = m => 31 - Math.clz32(m & -m); // digit index of lowest bit
  const SYM = '123456789ABCDEFG';
  const digit = i => SYM[i];
  const digits = m => { const o = []; for (let i = 0; i < 16; i++) if (m >> i & 1) o.push(SYM[i]); return o; };

  function hash(str) {
    let h = 2166136261;
    for (let i = 0; i < str.length; i++) { h ^= str.charCodeAt(i); h = Math.imul(h, 16777619); }
    return h >>> 0;
  }
  function makeRng(seed) {
    let a = hash(String(seed));
    const f = () => {
      a = (a + 0x6D2B79F5) | 0;
      let t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
    f.int = n => Math.floor(f() * n);
    f.pick = arr => arr[f.int(arr.length)];
    f.shuffle = arr => { for (let i = arr.length - 1; i > 0; i--) { const j = f.int(i + 1); [arr[i], arr[j]] = [arr[j], arr[i]]; } return arr; };
    return f;
  }

  const BOX = { 4: [2, 2], 6: [2, 3], 9: [3, 3], 12: [3, 4], 16: [4, 4] }; // rows, cols of a box

  /* ---------- geometry ---------- */
  const SAM_ORIGINS = [[0, 0], [0, 12], [6, 6], [12, 0], [12, 12]];
  const geoCache = {};
  function geometry(layout, D) {
    const key = layout + D;
    if (geoCache[key]) return geoCache[key];
    let R, C; const rc = []; const at = {};
    if (layout === 'samurai') {
      R = C = 21;
      const seen = new Set();
      for (const [r0, c0] of SAM_ORIGINS) for (let r = 0; r < 9; r++) for (let c = 0; c < 9; c++) seen.add((r0 + r) * 21 + c0 + c);
      [...seen].sort((a, b) => a - b).forEach(k => { at[k] = rc.length; rc.push([Math.floor(k / 21), k % 21]); });
    } else {
      R = C = D;
      for (let r = 0; r < D; r++) for (let c = 0; c < D; c++) { at[r * C + c] = rc.length; rc.push([r, c]); }
    }
    const idx = (r, c) => (r < 0 || c < 0 || r >= R || c >= C) ? -1 : (at[r * C + c] ?? -1);
    const g = { layout, D, R, C, n: rc.length, rc, idx };
    g.orth = rc.map(([r, c]) => [idx(r - 1, c), idx(r, c + 1), idx(r + 1, c), idx(r, c - 1)].filter(x => x >= 0));
    g.around = rc.map(([r, c]) => { const o = []; for (let a = -1; a < 2; a++) for (let b = -1; b < 2; b++) if (a || b) { const i = idx(r + a, c + b); if (i >= 0) o.push(i); } return o; });
    return (geoCache[key] = g);
  }
  function boxRegions(D) {
    const [br, bc] = BOX[D]; const out = [];
    for (let r = 0; r < D; r++) for (let c = 0; c < D; c++) out.push(Math.floor(r / br) * br + Math.floor(c / bc));
    return out;
  }

  /* ---------- constraint catalogue ---------- */
  const REL = {
    thermo: (a, b) => b > a,
    gt: (a, b) => b > a,
    whisper: (a, b) => Math.abs(a - b) >= 5,
    dutch: (a, b) => Math.abs(a - b) >= 4,
    kw: (a, b) => Math.abs(a - b) === 1,
    kb: (a, b) => a === 2 * b || b === 2 * a,
    x: (a, b) => a + b === 10,
    v: (a, b) => a + b === 5,
    nocon: (a, b) => Math.abs(a - b) !== 1,
    pal: (a, b) => a === b
  };
  const GLOBALS = ['diag', 'windoku', 'disjoint', 'knight', 'king', 'nocon'];
  const LOCALS = ['cage', 'thermo', 'arrow', 'kw', 'kb', 'x', 'v', 'whisper', 'dutch', 'renban', 'pal', 'odd', 'even', 'gt', 'sand', 'sky', 'lk', 'between', 'quad'];
  const CON_NAME = {
    diag: 'Diagonals', windoku: 'Windows', disjoint: 'Matching positions', knight: 'Knight move', king: 'King move', nocon: 'Non-consecutive',
    cage: 'Cage', thermo: 'Thermometer', arrow: 'Arrow', kw: 'White dot', kb: 'Black dot', x: 'X pair', v: 'V pair', whisper: 'Whisper line', dutch: 'Dutch whisper line',
    renban: 'Renban line', pal: 'Palindrome line', odd: 'Odd cell', even: 'Even cell', gt: 'Greater-than sign', sand: 'Sandwich clue', sky: 'Skyscraper clue', lk: 'Little killer clue', between: 'Between line', quad: 'Quadruple circle', innie: 'Rule of 45'
  };
  const CON_RULE = {
    diag: 'Both long diagonals contain every digit once.',
    windoku: 'The four shaded windows contain every digit once.',
    disjoint: 'Cells in the same position within their boxes are all different.',
    knight: 'Cells a chess knight’s move apart can’t hold the same digit.',
    king: 'Cells that touch, even at a corner, can’t hold the same digit.',
    nocon: 'Side-by-side cells can’t hold consecutive digits.',
    cage: 'Digits in a cage add up to its total and don’t repeat.',
    thermo: 'Digits increase along a thermometer, starting at the bulb.',
    arrow: 'Digits along an arrow add up to the digit in its circle.',
    kw: 'A white dot joins two consecutive digits.',
    kb: 'A black dot joins two digits where one is double the other.',
    x: 'An X joins two digits that add up to 10.',
    v: 'A V joins two digits that add up to 5.',
    whisper: 'Neighbours on a green line differ by at least 5.',
    dutch: 'Neighbours on an orange line differ by at least 4.',
    renban: 'A purple line holds a set of consecutive digits, in any order, without repeats.',
    pal: 'A grey line reads the same in both directions.',
    odd: 'Cells with a grey circle are odd.',
    even: 'Cells with a grey square are even.',
    gt: 'The sign points to the smaller of the two digits.',
    sand: 'A number outside the grid is the sum of the digits between the 1 and the 9 in that line.',
    sky: 'Digits are building heights. A number outside the grid is how many buildings you can see from there; taller ones hide shorter ones.',
    lk: 'A number with an arrow is the sum of the diagonal it points along. Digits may repeat there if the other rules allow it.',
    between: 'Digits on the line are strictly between the digits in its two circles.',
    quad: 'The digits in a small circle must all appear in the four cells around it.'
  };
  // Dots, X/V: a missing mark means nothing, and we say so.
  const PARTIAL = { kw: 1, kb: 1, x: 1, v: 1 };

  /* ---------- variants ---------- */
  const V = (id, name, blurb, o) => Object.assign({ id, name, blurb, size: 9, glob: [], clues: [], premium: true, group: 'Classic', levels: [0, 1, 2, 3, 4] }, o);
  const VARIANTS = [
    V('classic', 'Classic', 'Rows, columns and boxes. The original.', { premium: false }),
    V('mini4', 'Mini 4×4', 'One-minute puzzles with digits 1–4.', { size: 4, premium: false, levels: [0, 1] }),
    V('mini6', 'Mini 6×6', 'A coffee-break grid with digits 1–6.', { size: 6, premium: false, levels: [0, 1] }),
    V('jumbo12', 'Jumbo 12×12', 'Twelve symbols, twelve boxes.', { size: 12, levels: [0, 1, 2] }),
    V('giant16', 'Giant 16×16', 'Sixteen symbols: 1–9 and A–G.', { size: 16, big: true, levels: [0, 1, 2] }),
    V('samurai', 'Samurai', 'Five overlapping grids solved as one.', { layout: 'samurai', big: true, levels: [0, 1, 2] }),
    V('jigsaw', 'Jigsaw', 'Irregular regions replace the boxes.', { group: 'Regions', jig: true, premium: false }),
    V('diagonal', 'Diagonal X', 'Both long diagonals count too.', { group: 'Regions', glob: ['diag'], premium: false }),
    V('windoku', 'Windoku', 'Four extra windows inside the grid.', { group: 'Regions', glob: ['windoku'] }),
    V('disjoint', 'Disjoint', 'Matching box positions never repeat.', { group: 'Regions', glob: ['disjoint'] }),
    V('antiknight', 'Anti-Knight', 'No repeats a knight’s move apart.', { group: 'Chess', glob: ['knight'] }),
    V('antiking', 'Anti-King', 'No repeats touching, even at corners.', { group: 'Chess', glob: ['king'] }),
    V('nonconsecutive', 'Non-Consecutive', 'Neighbours are never one apart.', { group: 'Chess', glob: ['nocon'] }),
    V('killer', 'Killer', 'Cages with totals, few or no digits given.', { group: 'Sums', clues: ['cage'] }),
    V('arrow', 'Arrow', 'Shafts add up to their circles.', { group: 'Sums', clues: ['arrow'] }),
    V('littlekiller', 'Little Killer', 'Diagonal totals around the edge.', { group: 'Sums', clues: ['lk'] }),
    V('sandwich', 'Sandwich', 'Sums trapped between the 1 and the 9.', { group: 'Sums', clues: ['sand'] }),
    V('xv', 'XV', 'Pairs adding to 10 or 5.', { group: 'Pairs', clues: ['xv'] }),
    V('kropki', 'Kropki', 'White dots: consecutive. Black dots: double.', { group: 'Pairs', clues: ['kropki'] }),
    V('greater', 'Greater Than', 'Inequality signs inside every box.', { group: 'Pairs', clues: ['gt'] }),
    V('evenodd', 'Even-Odd', 'Circles are odd, squares are even.', { group: 'Pairs', clues: ['parity'], premium: false }),
    V('quadruple', 'Quadruple', 'Corner circles list digits around them.', { group: 'Pairs', clues: ['quad'] }),
    V('thermo', 'Thermo', 'Digits climb from the bulb.', { group: 'Lines', clues: ['thermo'] }),
    V('whispers', 'German Whispers', 'Line neighbours differ by 5 or more.', { group: 'Lines', clues: ['whisper'] }),
    V('dutch', 'Dutch Whispers', 'Line neighbours differ by 4 or more.', { group: 'Lines', clues: ['dutch'] }),
    V('renban', 'Renban', 'Lines hold consecutive sets, any order.', { group: 'Lines', clues: ['renban'] }),
    V('palindrome', 'Palindrome', 'Lines read the same both ways.', { group: 'Lines', clues: ['pal'] }),
    V('between', 'Between Lines', 'Line digits sit between the end circles.', { group: 'Lines', clues: ['between'] }),
    V('skyscraper', 'Skyscraper', 'Count the visible towers from the edge.', { group: 'Sums', clues: ['sky'] }),
    V('fusion', 'Fusion', 'Two rule sets combined in one grid.', { group: 'Fusion', fusion: true })
  ];
  const VBY = Object.fromEntries(VARIANTS.map(v => [v.id, v]));
  const FUSIONS = [
    [['diag'], ['cage']], [['knight'], ['thermo']], [['king'], ['kropki']], [[], ['whisper', 'renban']], [[], ['thermo', 'kropki']],
    [[], ['arrow', 'xv']], [['diag'], ['arrow']], [[], ['pal', 'thermo']], [['windoku'], ['parity']], [[], ['quad', 'thermo']],
    [['knight'], ['kropki']], [[], ['renban', 'xv']], [['disjoint'], ['between']], [['diag'], ['whisper']], [[], ['cage', 'thermo']]
  ];
  const LEVELS = ['Easy', 'Medium', 'Hard', 'Expert', 'Master'];

  /* ---------- model: turns a puzzle into houses, peers and rules ---------- */
  function buildModel(p) {
    const g = geometry(p.layout || 'square', p.size), D = p.size, n = g.n, ALL = (1 << D) - 1;
    const houses = [], groups = [], rules = [];
    const init = new Int32Array(n).fill(ALL);
    if (g.layout === 'samurai') {
      const done = new Set();
      SAM_ORIGINS.forEach(([r0, c0], gi) => {
        for (let i = 0; i < 9; i++) {
          const row = [], col = [], box = [];
          for (let j = 0; j < 9; j++) {
            row.push(g.idx(r0 + i, c0 + j)); col.push(g.idx(r0 + j, c0 + i));
            box.push(g.idx(r0 + Math.floor(i / 3) * 3 + Math.floor(j / 3), c0 + (i % 3) * 3 + j % 3));
          }
          houses.push({ kind: 'row', i, g: gi, cells: row }, { kind: 'col', i, g: gi, cells: col });
          const k = box.join(); if (!done.has(k)) { done.add(k); houses.push({ kind: 'box', i, g: gi, cells: box }); }
        }
      });
    } else {
      const reg = p.regions || boxRegions(D);
      for (let i = 0; i < D; i++) {
        const row = [], col = [];
        for (let j = 0; j < D; j++) { row.push(i * D + j); col.push(j * D + i); }
        houses.push({ kind: 'row', i, g: 0, cells: row }, { kind: 'col', i, g: 0, cells: col });
      }
      for (let i = 0; i < D; i++) { const cells = []; for (let k = 0; k < n; k++) if (reg[k] === i) cells.push(k); houses.push({ kind: p.regions ? 'region' : 'box', i, g: 0, cells }); }
    }
    const pairs = [];
    const offs = (list) => { for (let a = 0; a < n; a++) for (const [dr, dc] of list) { const b = g.idx(g.rc[a][0] + dr, g.rc[a][1] + dc); if (b >= 0) pairs.push([a, b]); } };
    const tables = {};
    const table = t => tables[t] || (tables[t] = (() => {
      const f = new Int32Array(D), b = new Int32Array(D);
      for (let i = 0; i < D; i++) for (let j = 0; j < D; j++) if (REL[t](i + 1, j + 1)) { f[i] |= 1 << j; b[j] |= 1 << i; }
      return { f, b };
    })());
    const chain = (t, cells, con) => rules.push({ t, con, cells, kind: 'chain', T: table(t) });

    for (const con of p.cons || []) {
      const c = con.c;
      switch (con.t) {
        case 'diag': {
          const a = [], b = []; for (let i = 0; i < D; i++) { a.push(i * D + i); b.push(i * D + D - 1 - i); }
          houses.push({ kind: 'diag', i: 0, g: 0, cells: a }, { kind: 'diag', i: 1, g: 0, cells: b }); break;
        }
        case 'windoku': [[1, 1], [1, 5], [5, 1], [5, 5]].forEach(([r0, c0], i) => {
          const cells = []; for (let r = 0; r < 3; r++) for (let q = 0; q < 3; q++) cells.push((r0 + r) * 9 + c0 + q);
          houses.push({ kind: 'window', i, g: 0, cells });
        }); break;
        case 'disjoint': { const [br, bc] = BOX[D]; for (let i = 0; i < D; i++) { const cells = []; for (let k = 0; k < n; k++) if ((g.rc[k][0] % br) * bc + g.rc[k][1] % bc === i) cells.push(k); houses.push({ kind: 'position', i, g: 0, cells }); } break; }
        case 'knight': offs([[1, 2], [2, 1], [1, -2], [2, -1]]); break;
        case 'king': offs([[1, 1], [1, -1]]); break;
        case 'nocon': for (let a = 0; a < n; a++) for (const b of g.orth[a]) if (b > a) chain('nocon', [a, b], con); break;
        case 'cage': groups.push(c); if (con.s) rules.push({ t: 'cage', con, cells: c, kind: 'sum', s: con.s }); break;
        case 'odd': c.forEach(k => { for (let i = 1; i < D; i += 2) init[k] &= ~(1 << i); }); break;
        case 'even': c.forEach(k => { for (let i = 0; i < D; i += 2) init[k] &= ~(1 << i); }); break;
        case 'pal': for (let i = 0, j = c.length - 1; i < j; i++, j--) chain('pal', [c[i], c[j]], con); break;
        case 'renban': groups.push(c); rules.push({ t: 'renban', con, cells: c, kind: 'renban' }); break;
        case 'arrow': rules.push({ t: 'arrow', con, cells: c, kind: 'arrow' }); break;
        case 'between': rules.push({ t: 'between', con, cells: c, kind: 'between' }); break;
        case 'sand': rules.push({ t: 'sand', con, cells: c, kind: 'sand', s: con.s }); break;
        case 'sky': rules.push({ t: 'sky', con, cells: c, kind: 'sky', s: con.s }); break;
        case 'lk': rules.push({ t: 'lk', con, cells: c, kind: 'diagsum', s: con.s }); break;
        case 'quad': rules.push({ t: 'quad', con, cells: c, kind: 'quad', m: con.d.reduce((m, d) => m | 1 << (d - 1), 0) }); break;
        default: if (REL[con.t]) chain(con.t, c, con);
      }
    }
    const sees = new Uint8Array(n * n);
    const link = (a, b) => { if (a !== b) { sees[a * n + b] = 1; sees[b * n + a] = 1; } };
    for (const h of houses) for (const a of h.cells) for (const b of h.cells) link(a, b);
    for (const h of groups) for (const a of h) for (const b of h) link(a, b);
    for (const [a, b] of pairs) link(a, b);
    const peers = []; for (let a = 0; a < n; a++) { const o = []; for (let b = 0; b < n; b++) if (sees[a * n + b]) o.push(b); peers.push(o); }

    const m = { p, g, D, n, ALL, houses, groups, rules, innies: [], init, sees, peers };
    if (g.layout !== 'samurai') buildInnies(m);
    m.houseOf = Array.from({ length: n }, () => []);
    houses.forEach((h, i) => h.cells.forEach(k => m.houseOf[k].push(i)));
    for (const r of m.rules.concat(m.innies)) if (r.kind !== 'chain') r.memo = new Map();
    return m;
  }

  // Rule of 45: leftover cells when cages almost fill (or barely overflow) a set of rows/columns/boxes.
  function buildInnies(m) {
    const cages = (m.p.cons || []).filter(c => c.t === 'cage' && c.s);
    if (cages.length < 4) return;
    const total = m.D * (m.D + 1) / 2, seen = new Set();
    const add = (cells, s, region) => {
      if (!cells.length || cells.length > 4 || s <= 0) return;
      const key = cells.slice().sort((a, b) => a - b).join() + ':' + s;
      if (seen.has(key)) return; seen.add(key);
      m.innies.push({ t: 'innie', con: { t: 'innie' }, cells, kind: 'sum', s, region });
    };
    const scan = (hs, label) => {
      const set = new Set(); hs.forEach(h => h.cells.forEach(k => set.add(k)));
      let inside = 0, over = 0, covered = 0; const inC = new Set(), out = [];
      for (const cg of cages) {
        const hit = cg.c.filter(k => set.has(k)).length; if (!hit) continue;
        covered += hit; over += cg.s;
        if (hit === cg.c.length) { inside += cg.s; cg.c.forEach(k => inC.add(k)); } else cg.c.forEach(k => { if (!set.has(k)) out.push(k); });
      }
      add([...set].filter(k => !inC.has(k)), total * hs.length - inside, label);
      if (covered === set.size) add(out, over - total * hs.length, label);
    };
    for (const kind of ['row', 'col']) {
      const hs = m.houses.filter(h => h.kind === kind);
      for (let w = 1; w <= 3; w++) for (let i = 0; i + w <= hs.length; i++) scan(hs.slice(i, i + w), (kind === 'row' ? 'row' : 'column') + (w > 1 ? 's ' + (i + 1) + '–' + (i + w) : ' ' + (i + 1)));
    }
    m.houses.filter(h => h.kind === 'box' || h.kind === 'region').forEach(h => scan([h], 'box ' + (h.i + 1)));
  }

  /* ---------- rule propagation: returns [[cell, removedMask]] or null ---------- */
  function runRule(m, r, cand) {
    const c = r.cells, k = c.length;
    if (r.kind === 'chain') {
      const cur = new Array(k); for (let i = 0; i < k; i++) cur[i] = cand[c[i]];
      for (let i = 1; i < k; i++) { let u = 0, x = cur[i - 1]; while (x) { const b = lowBit(x); x &= x - 1; u |= r.T.f[b]; } cur[i] &= u; }
      for (let i = k - 2; i >= 0; i--) { let u = 0, x = cur[i + 1]; while (x) { const b = lowBit(x); x &= x - 1; u |= r.T.b[b]; } cur[i] &= u; }
      return diff(c, cand, cur);
    }
    let key = ''; for (let i = 0; i < k; i++) key += String.fromCharCode(cand[c[i]] + 32);
    let sup = r.memo.get(key);
    if (!sup) {
      sup = SUPPORT[r.kind](m, r, c.map(i => cand[i]));
      if (r.memo.size > 4000) r.memo.clear();
      r.memo.set(key, sup);
    }
    return diff(c, cand, sup);
  }
  function diff(cells, cand, cur) {
    let out = null;
    for (let i = 0; i < cells.length; i++) { const e = cand[cells[i]] & ~cur[i]; if (e) (out || (out = [])).push([cells[i], e]); }
    return out;
  }
  function sumDfs(m, cells, cs, lo, hi, onHit) {
    // enumerates assignments (cells that see each other differ) with lo <= total <= hi
    const k = cells.length, ord = cells.map((_, i) => i).sort((a, b) => POP[cs[a]] - POP[cs[b]]);
    const minS = new Array(k + 1).fill(0), maxS = new Array(k + 1).fill(0);
    for (let i = k - 1; i >= 0; i--) { const x = cs[ord[i]]; if (!x) return; minS[i] = minS[i + 1] + lowBit(x) + 1; maxS[i] = maxS[i + 1] + 32 - Math.clz32(x); }
    const pick = new Array(k).fill(-1);
    (function go(i, s) {
      if (s + minS[i] > hi || s + maxS[i] < lo) return;
      if (i === k) { onHit(pick, s); return; }
      const q = ord[i]; let x = cs[q];
      for (let j = 0; j < i; j++) if (m.sees[cells[q] * m.n + cells[ord[j]]]) x &= ~(1 << pick[ord[j]]);
      while (x) { const b = lowBit(x); x &= x - 1; pick[q] = b; go(i + 1, s + b + 1); }
    })(0, 0);
  }
  const SUPPORT = {
    sum(m, r, cs) {
      const sup = cs.map(() => 0);
      sumDfs(m, r.cells, cs, r.s, r.s, p => { for (let i = 0; i < p.length; i++) sup[i] |= 1 << p[i]; });
      return sup;
    },
    arrow(m, r, cs) {
      const sup = cs.map(() => 0), sh = r.cells.slice(1), sc = cs.slice(1), o = r.cells[0];
      sumDfs(m, sh, sc, 1, m.D, (p, s) => {
        const bit = 1 << (s - 1); if (!(cs[0] & bit)) return;
        for (let i = 0; i < p.length; i++) if (p[i] === s - 1 && m.sees[o * m.n + sh[i]]) return;
        sup[0] |= bit; for (let i = 0; i < p.length; i++) sup[i + 1] |= 1 << p[i];
      });
      return sup;
    },
    renban(m, r, cs) {
      const k = cs.length, sup = cs.map(() => 0);
      for (let s = 0; s + k <= m.D; s++) {
        const w = ((1 << k) - 1) << s, pick = [];
        (function go(i, used) {
          if (i === k) { for (let j = 0; j < k; j++) sup[j] |= 1 << pick[j]; return; }
          let x = cs[i] & w & ~used; while (x) { const b = lowBit(x); x &= x - 1; pick[i] = b; go(i + 1, used | 1 << b); }
        })(0, 0);
      }
      return sup;
    },
    between(m, r, cs) {
      const k = cs.length, sup = cs.map(() => 0), sees = m.sees[r.cells[0] * m.n + r.cells[k - 1]];
      for (let a = 0; a < m.D; a++) if (cs[0] >> a & 1) for (let b = 0; b < m.D; b++) if (cs[k - 1] >> b & 1) {
        if (a === b && (sees || k > 2)) continue;
        const lo = Math.min(a, b), hi = Math.max(a, b), w = ((1 << hi) - 1) & ~((1 << (lo + 1)) - 1);
        let ok = true; for (let i = 1; i < k - 1; i++) if (!(cs[i] & w)) { ok = false; break; }
        if (!ok) continue;
        sup[0] |= 1 << a; sup[k - 1] |= 1 << b; for (let i = 1; i < k - 1; i++) sup[i] |= cs[i] & w;
      }
      return sup;
    },
    diagsum(m, r, cs) {
      const k = cs.length, S = r.s, F = [new Uint8Array(S + 1)]; F[0][0] = 1;
      for (let i = 0; i < k; i++) { const nx = new Uint8Array(S + 1); for (let s = 0; s <= S; s++) if (F[i][s]) for (let b = 0; b < m.D && s + b + 1 <= S; b++) if (cs[i] >> b & 1) nx[s + b + 1] = 1; F.push(nx); }
      let back = new Uint8Array(S + 1); back[S] = 1; const sup = cs.map(() => 0);
      for (let i = k - 1; i >= 0; i--) {
        const nb = new Uint8Array(S + 1);
        for (let s = 0; s <= S; s++) if (F[i][s]) for (let b = 0; b < m.D && s + b + 1 <= S; b++) if ((cs[i] >> b & 1) && back[s + b + 1]) { sup[i] |= 1 << b; nb[s] = 1; }
        back = nb;
      }
      return sup;
    },
    quad(m, r, cs) {
      const sup = [0, 0, 0, 0], need = r.m;
      (function go(i, got, pick) {
        if (POP[need & ~got] > 4 - i) return;
        if (i === 4) { for (let j = 0; j < 4; j++) sup[j] |= pick[j]; return; }
        let req = cs[i] & need & ~got;
        while (req) { const bit = req & -req; req &= req - 1; pick[i] = bit; go(i + 1, got | bit, pick); }
        const free = cs[i] & ~(need & ~got); if (free) { pick[i] = free; go(i + 1, got, pick); }
      })(0, 0, [0, 0, 0, 0]);
      return sup;
    },
    sand(m, r, cs) {
      const D = m.D, k = cs.length, sup = cs.map(() => 0), lo = 1, hi = 1 << (D - 1), mid = m.ALL & ~lo & ~hi;
      for (let i = 0; i < k; i++) for (let j = i + 1; j < k; j++) {
        const f = (cs[i] & lo) && (cs[j] & hi), b = (cs[i] & hi) && (cs[j] & lo);
        if (!f && !b) continue;
        const len = j - i - 1; let ok = r.s === 0 && len === 0; const loc = new Array(k).fill(0);
        if (len > 0 && r.s > 0) {
          // choose digit sets with the right size and sum, then require a matching inside
          for (let set = mid; set; set = (set - 1) & mid) {
            if (POP[set] !== len || sumOf(set) !== r.s) continue;
            const pick = [];
            const got = matchSupport(cs, i + 1, j, set, pick, loc); if (got) ok = true;
          }
        }
        if (!ok) continue;
        for (let q = 0; q < k; q++) {
          if (q === i) sup[q] |= (f ? lo : 0) | (b ? hi : 0);
          else if (q === j) sup[q] |= (f ? hi : 0) | (b ? lo : 0);
          else if (q > i && q < j) sup[q] |= loc[q];
          else sup[q] |= cs[q] & mid;
        }
      }
      return sup;
    },
    sky(m, r, cs) {
      const D = m.D, F = SKY_F, B = SKY_B, full = m.ALL; F.fill(0, 0, full + 1); B.fill(0, 0, full + 1);
      F[0] = 1; const byP = popOrder(D);
      const top = x => 32 - Math.clz32(x); // height of tallest so far
      for (const mask of byP) { if (!F[mask] || mask === full) continue; let x = cs[POP[mask]] & ~mask; const t = top(mask); while (x) { const b = lowBit(x); x &= x - 1; F[mask | 1 << b] |= b + 1 > t ? F[mask] << 1 : F[mask]; } }
      B[full] = 1; const sup = cs.map(() => 0);
      for (let q = byP.length - 1; q >= 0; q--) {
        const mask = byP[q]; if (mask === full || !F[mask]) continue; const pos = POP[mask], t = top(mask); let x = cs[pos] & ~mask;
        while (x) {
          const b = lowBit(x); x &= x - 1; const up = b + 1 > t ? 1 : 0, bk = B[mask | 1 << b] << up; if (!bk) continue;
          B[mask] |= bk;
          for (let s = 0; s <= r.s; s++) if ((F[mask] >> s & 1) && (bk >> (r.s - s) & 1)) { sup[pos] |= 1 << b; break; }
        }
      }
      return sup;
    }
  };
  const SKY_F = new Int32Array(1 << 9), SKY_B = new Int32Array(1 << 9);
  const popCache = {};
  const popOrder = D => popCache[D] || (popCache[D] = Array.from({ length: 1 << D }, (_, i) => i).sort((a, b) => POP[a] - POP[b] || a - b));
  const sumOf = mask => { let s = 0; while (mask) { s += lowBit(mask) + 1; mask &= mask - 1; } return s; };
  function matchSupport(cs, i, j, set, pick, loc) {
    if (i === j) { return true; }
    let any = false, x = cs[i] & set;
    while (x) { const bit = x & -x; x &= x - 1; if (matchSupport(cs, i + 1, j, set & ~bit, pick, loc)) { loc[i] |= bit; any = true; } }
    return any;
  }

  /* ---------- state ---------- */
  function newState(m, vals, elim) {
    const st = { cand: Int32Array.from(m.init), val: new Uint8Array(m.n), left: m.n, bad: false };
    if (elim) for (let i = 0; i < m.n; i++) st.cand[i] &= ~(elim[i] || 0);
    for (let i = 0; i < m.n; i++) if (vals[i]) { if (elim) st.cand[i] |= m.init[i] & 1 << (vals[i] - 1); place(m, st, i, vals[i] - 1); }
    return st;
  }
  function place(m, st, cell, d) {
    const bit = 1 << d;
    if (!(st.cand[cell] & bit)) { st.bad = true; }
    if (!st.val[cell]) st.left--;
    st.val[cell] = d + 1; st.cand[cell] = bit;
    const ps = m.peers[cell];
    for (let i = 0; i < ps.length; i++) { const q = ps[i]; if (st.cand[q] & bit) { st.cand[q] &= ~bit; if (!st.cand[q]) st.bad = true; } }
  }
  function applyStep(m, st, s) {
    if (s.elims) for (const [c, e] of s.elims) { st.cand[c] &= ~e; if (!st.cand[c]) st.bad = true; }
    if (s.place) place(m, st, s.place[0], s.place[1]);
  }
  const copyState = st => ({ cand: st.cand.slice(), val: st.val.slice(), left: st.left, bad: st.bad });

  /* ---------- techniques ---------- */
  const TECH = {
    full: { n: 'Last cell', l: 1, w: 1 }, hidden1: { n: 'Hidden single', l: 1, w: 2 }, naked1: { n: 'Naked single', l: 1, w: 3 }, rule: { n: 'Rule deduction', l: 1, w: 4 },
    locked: { n: 'Locked candidates', l: 2, w: 12 }, pair: { n: 'Naked pair', l: 2, w: 16 }, hpair: { n: 'Hidden pair', l: 2, w: 20 }, innie: { n: 'Rule of 45', l: 2, w: 10 },
    triple: { n: 'Naked triple', l: 3, w: 30 }, htriple: { n: 'Hidden triple', l: 3, w: 36 }, xwing: { n: 'X-Wing', l: 3, w: 40 }, turbot: { n: 'Turbot fish', l: 3, w: 44 }, quad4: { n: 'Naked quad', l: 3, w: 46 },
    xywing: { n: 'XY-Wing', l: 4, w: 60 }, xyzwing: { n: 'XYZ-Wing', l: 4, w: 66 }, swordfish: { n: 'Swordfish', l: 4, w: 70 }, color: { n: 'Simple colouring', l: 4, w: 72 }, xychain: { n: 'XY-Chain', l: 4, w: 85 }, jellyfish: { n: 'Jellyfish', l: 4, w: 90 },
    contra: { n: 'Contradiction', l: 5, w: 120 }
  };
  const step = (tech, o) => Object.assign({ tech, elims: null, place: null, cells: [], uses: [], digits: 0 }, o);
  const elimSeen = (m, st, bit, srcs) => {
    // cells that see every source lose the digit
    let out = null; const base = m.peers[srcs[0]];
    for (const q of base) { if (!(st.cand[q] & bit) || st.val[q]) continue; let ok = true; for (let i = 1; i < srcs.length; i++) if (q === srcs[i] || !m.sees[q * m.n + srcs[i]]) { ok = false; break; } if (ok) (out || (out = [])).push([q, bit]); }
    return out;
  };

  const FIND = {
    full(m, st) {
      for (const h of m.houses) { let e = -1, k = 0; for (const c of h.cells) if (!st.val[c]) { e = c; if (++k > 1) break; } if (k === 1 && POP[st.cand[e]] === 1) return step('full', { place: [e, lowBit(st.cand[e])], cells: h.cells, uses: [e], house: h, digits: st.cand[e] }); }
      return null;
    },
    hidden1(m, st) {
      for (const h of m.houses) {
        let once = 0, twice = 0; const cs = h.cells;
        for (let i = 0; i < cs.length; i++) { const x = st.cand[cs[i]]; twice |= once & x; once |= x; }
        if (once !== m.ALL) { st.bad = true; return null; }
        let u = once & ~twice;
        while (u) { const bit = u & -u; u &= u - 1; for (let i = 0; i < cs.length; i++) if (st.cand[cs[i]] & bit) { if (!st.val[cs[i]]) return step('hidden1', { place: [cs[i], lowBit(bit)], cells: cs, uses: cs, house: h, digits: bit, useMask: bit }); break; } }
      }
      return null;
    },
    naked1(m, st) {
      for (let c = 0; c < m.n; c++) if (!st.val[c] && POP[st.cand[c]] === 1) return step('naked1', { place: [c, lowBit(st.cand[c])], cells: [c], uses: [c], digits: st.cand[c] });
      return null;
    },
    rule(m, st) {
      for (const r of m.rules) { const e = runRule(m, r, st.cand); if (e) return step('rule', { elims: e, cells: r.cells, uses: r.cells, rule: r }); }
      return null;
    },
    innie(m, st) {
      for (const r of m.innies) { const e = runRule(m, r, st.cand); if (e) return step('innie', { elims: e, cells: r.cells, uses: r.cells, rule: r }); }
      return null;
    },
    locked(m, st) {
      for (const h of m.houses) for (let d = 0; d < m.D; d++) {
        const bit = 1 << d, cs = []; let solved = false;
        for (const c of h.cells) if (st.cand[c] & bit) { if (st.val[c]) { solved = true; break; } cs.push(c); if (cs.length > 5) break; }
        if (solved || cs.length < 2 || cs.length > 5) continue;
        const e = elimSeen(m, st, bit, cs); if (e) return step('locked', { elims: e, cells: cs, uses: h.cells, house: h, digits: bit, useMask: bit });
      }
      return null;
    },
    naked(m, st, k, name) {
      for (const h of m.houses) {
        const open = h.cells.filter(c => !st.val[c]); if (open.length <= k) continue;
        const cs = open.filter(c => POP[st.cand[c]] <= k); if (cs.length < k) continue;
        const found = combos(cs, k, (sel) => {
          let u = 0; for (const c of sel) u |= st.cand[c]; if (POP[u] !== k) return null;
          const e = []; for (const q of open) if (!sel.includes(q) && (st.cand[q] & u)) e.push([q, st.cand[q] & u]);
          return e.length ? step(name, { elims: e, cells: sel.slice(), uses: sel.slice(), house: h, digits: u }) : null;
        });
        if (found) return found;
      }
      return null;
    },
    hidden(m, st, k, name) {
      for (const h of m.houses) {
        const open = h.cells.filter(c => !st.val[c]); if (open.length <= k) continue;
        const ds = [], where = {};
        for (let d = 0; d < m.D; d++) { const w = open.filter(c => st.cand[c] >> d & 1); if (w.length >= 1 && w.length <= k) { ds.push(d); where[d] = w; } }
        if (ds.length < k) continue;
        const found = combos(ds, k, sel => {
          const cs = new Set(); let u = 0; for (const d of sel) { u |= 1 << d; where[d].forEach(c => cs.add(c)); } if (cs.size !== k) return null;
          const e = []; for (const c of cs) if (st.cand[c] & ~u) e.push([c, st.cand[c] & ~u]);
          return e.length ? step(name, { elims: e, cells: [...cs], uses: h.cells, house: h, digits: u, useMask: u }) : null;
        });
        if (found) return found;
      }
      return null;
    },
    fish(m, st, k, name) {
      const grids = m.g.layout === 'samurai' ? 5 : 1;
      for (let gi = 0; gi < grids; gi++) for (const [bk, ck] of [['row', 'col'], ['col', 'row']]) {
        const base = m.houses.filter(h => h.g === gi && h.kind === bk), cover = m.houses.filter(h => h.g === gi && h.kind === ck);
        for (let d = 0; d < m.D; d++) {
          const bit = 1 << d, rows = [];
          base.forEach((h, i) => { let w = 0, solved = false; h.cells.forEach((c, j) => { if (st.cand[c] & bit) { if (st.val[c]) solved = true; w |= 1 << j; } }); if (!solved && POP[w] >= 2 && POP[w] <= k) rows.push([i, w]); });
          if (rows.length < k) continue;
          const found = combos(rows, k, sel => {
            let u = 0; for (const r of sel) u |= r[1]; if (POP[u] !== k) return null;
            const bs = sel.map(r => r[0]), e = [], cells = [];
            for (const b of bs) base[b].cells.forEach((c, j) => { if (st.cand[c] & bit) cells.push(c); });
            for (let j = 0; j < m.D; j++) if (u >> j & 1) cover[j].cells.forEach((c, i) => { if (!bs.includes(i) && (st.cand[c] & bit)) e.push([c, bit]); });
            return e.length ? step(name, { elims: e, cells, uses: [].concat(...bs.map(b => base[b].cells)), digits: bit, useMask: bit, lines: bs, base: bk }) : null;
          });
          if (found) return found;
        }
      }
      return null;
    },
    turbot(m, st) {
      for (let d = 0; d < m.D; d++) {
        const bit = 1 << d, L = strongLinks(m, st, bit);
        for (let i = 0; i < L.length; i++) for (let j = 0; j < L.length; j++) if (i !== j) for (const [a, b] of [[L[i][0], L[i][1]], [L[i][1], L[i][0]]]) for (const [c, e] of [[L[j][0], L[j][1]], [L[j][1], L[j][0]]]) {
          if (b === c || a === c || a === e || b === e || !m.sees[b * m.n + c]) continue;
          const el = elimSeen(m, st, bit, [a, e]);
          if (el) return step('turbot', { elims: el, cells: [a, b, c, e], uses: L[i][2].cells.concat(L[j][2].cells), digits: bit, useMask: bit });
        }
      }
      return null;
    },
    xywing(m, st) { return wing(m, st, 2, 'xywing'); },
    xyzwing(m, st) { return wing(m, st, 3, 'xyzwing'); },
    color(m, st) {
      for (let d = 0; d < m.D; d++) {
        const bit = 1 << d, L = strongLinks(m, st, bit); if (L.length < 2) continue;
        const adj = new Map(); for (const [a, b, h] of L) { if (!adj.has(a)) adj.set(a, []); if (!adj.has(b)) adj.set(b, []); adj.get(a).push([b, h]); adj.get(b).push([a, h]); }
        const col = new Map();
        for (const s of adj.keys()) {
          if (col.has(s)) continue; const comp = [s], hs = new Set(); col.set(s, 0);
          for (let i = 0; i < comp.length; i++) for (const [q, h] of adj.get(comp[i])) { hs.add(h); if (!col.has(q)) { col.set(q, 1 - col.get(comp[i])); comp.push(q); } }
          if (comp.length < 3) continue;
          const A = comp.filter(c => !col.get(c)), B = comp.filter(c => col.get(c)), uses = [].concat(...[...hs].map(h => h.cells));
          for (const S of [A, B]) for (let i = 0; i < S.length; i++) for (let j = i + 1; j < S.length; j++) if (m.sees[S[i] * m.n + S[j]]) return step('color', { elims: S.map(c => [c, bit]), cells: comp, uses, digits: bit, useMask: bit, clash: [S[i], S[j]] });
          const e = []; for (let q = 0; q < m.n; q++) if (!st.val[q] && (st.cand[q] & bit) && !comp.includes(q) && A.some(a => m.sees[a * m.n + q]) && B.some(b => m.sees[b * m.n + q])) e.push([q, bit]);
          if (e.length) return step('color', { elims: e, cells: comp, uses, digits: bit, useMask: bit });
        }
      }
      return null;
    },
    xychain(m, st) {
      const biv = []; for (let c = 0; c < m.n; c++) if (!st.val[c] && POP[st.cand[c]] === 2) biv.push(c);
      if (biv.length < 4) return null;
      const nb = new Map(biv.map(c => [c, biv.filter(q => m.sees[c * m.n + q] && (st.cand[c] & st.cand[q]))]));
      let budget = 60000;
      for (const s of biv) for (const end of [st.cand[s] & -st.cand[s], st.cand[s] & (st.cand[s] - 1)]) {
        // the chain starts at s with "end" as the digit removed at both ends
        const path = [s];
        const hit = (function go(c, carry) {
          if (path.length > 9 || --budget < 0) return null;
          for (const q of nb.get(c)) {
            if (!(st.cand[q] & carry) || path.includes(q)) continue; const nx = st.cand[q] & ~carry; path.push(q);
            if (nx === end && path.length >= 4) { const e = elimSeen(m, st, end, [s, q]); const e2 = e && e.filter(x => !path.includes(x[0])); if (e2 && e2.length) return step('xychain', { elims: e2, cells: path.slice(), uses: path.slice(), digits: end }); }
            const r = go(q, nx); if (r) return r; path.pop();
          }
          return null;
        })(s, st.cand[s] & ~end);
        if (hit) return hit; if (budget < 0) return null;
      }
      return null;
    },
    contra(m, st) {
      const order = []; for (let c = 0; c < m.n; c++) if (!st.val[c]) order.push(c); order.sort((a, b) => POP[st.cand[a]] - POP[st.cand[b]]);
      for (const c of order) { let x = st.cand[c]; while (x) { const bit = x & -x; x &= x - 1; const t = copyState(st); place(m, t, c, lowBit(bit)); if (!propagate(m, t)) return step('contra', { elims: [[c, bit]], cells: [c], uses: [c], digits: bit }); } }
      return null;
    }
  };
  function combos(arr, k, fn) {
    const sel = [];
    return (function go(i) {
      if (sel.length === k) return fn(sel);
      for (let j = i; j <= arr.length - (k - sel.length); j++) { sel.push(arr[j]); const r = go(j + 1); if (r) return r; sel.pop(); }
      return null;
    })(0);
  }
  function strongLinks(m, st, bit) {
    const out = [], seen = new Set();
    for (const h of m.houses) { let a = -1, b = -1, k = 0; for (const c of h.cells) if (!st.val[c] && (st.cand[c] & bit)) { k++; if (k === 1) a = c; else if (k === 2) b = c; else break; } if (k === 2) { const key = Math.min(a, b) * m.n + Math.max(a, b); if (!seen.has(key)) { seen.add(key); out.push([a, b, h]); } } }
    return out;
  }
  function wing(m, st, k, name) {
    for (let p = 0; p < m.n; p++) {
      if (st.val[p] || POP[st.cand[p]] !== k) continue;
      const ws = m.peers[p].filter(q => !st.val[q] && POP[st.cand[q]] === 2 && (k === 3 ? (st.cand[q] & ~st.cand[p]) === 0 : POP[st.cand[q] & st.cand[p]] === 1));
      for (let i = 0; i < ws.length; i++) for (let j = i + 1; j < ws.length; j++) {
        const a = st.cand[ws[i]], b = st.cand[ws[j]], z = a & b;
        if (POP[z] !== 1 || a === b) continue;
        if (k === 2 ? (z & st.cand[p]) || ((a | b) & st.cand[p]) !== st.cand[p] : (a | b) !== st.cand[p]) continue;
        const e = elimSeen(m, st, z, k === 3 ? [p, ws[i], ws[j]] : [ws[i], ws[j]]);
        if (e) return step(name, { elims: e, cells: [p, ws[i], ws[j]], uses: [p, ws[i], ws[j]], digits: z });
      }
    }
    return null;
  }
  const ORDER = [
    ['full', (m, s) => FIND.full(m, s)], ['hidden1', (m, s) => FIND.hidden1(m, s)], ['naked1', (m, s) => FIND.naked1(m, s)], ['rule', (m, s) => FIND.rule(m, s)],
    ['innie', (m, s) => FIND.innie(m, s)], ['locked', (m, s) => FIND.locked(m, s)], ['pair', (m, s) => FIND.naked(m, s, 2, 'pair')], ['hpair', (m, s) => FIND.hidden(m, s, 2, 'hpair')],
    ['triple', (m, s) => FIND.naked(m, s, 3, 'triple')], ['htriple', (m, s) => FIND.hidden(m, s, 3, 'htriple')], ['xwing', (m, s) => FIND.fish(m, s, 2, 'xwing')], ['turbot', (m, s) => FIND.turbot(m, s)], ['quad4', (m, s) => FIND.naked(m, s, 4, 'quad4')],
    ['xywing', (m, s) => FIND.xywing(m, s)], ['xyzwing', (m, s) => FIND.xyzwing(m, s)], ['swordfish', (m, s) => FIND.fish(m, s, 3, 'swordfish')], ['color', (m, s) => FIND.color(m, s)], ['xychain', (m, s) => FIND.xychain(m, s)], ['jellyfish', (m, s) => FIND.fish(m, s, 4, 'jellyfish')],
    ['contra', (m, s) => FIND.contra(m, s)]
  ];
  function nextStep(m, st, maxL) {
    for (const [name, fn] of ORDER) { if (TECH[name].l > maxL) break; const s = fn(m, st); if (st.bad) return null; if (s) return s; }
    return null;
  }
  // Runs the logic solver. record -> keep the steps.
  function solveLogic(m, vals, maxL, record, elim) {
    const st = newState(m, vals, elim), used = {}, steps = []; let score = 0, level = 1;
    while (st.left && !st.bad) {
      const s = nextStep(m, st, maxL); if (!s) break;
      used[s.tech] = (used[s.tech] || 0) + 1; score += TECH[s.tech].w; if (TECH[s.tech].l > level) level = TECH[s.tech].l;
      if (record) steps.push(s);
      applyStep(m, st, s);
    }
    return { ok: !st.left && !st.bad, bad: st.bad, st, used, steps, score, level };
  }

  /* ---------- backtracking (solution fill, studio check) ---------- */
  function propagate(m, st) {
    for (;;) {
      if (st.bad) return false; if (!st.left) { for (const r of m.rules) if (runRule(m, r, st.cand)) return false; return true; }
      let moved = false;
      for (let c = 0; c < m.n; c++) if (!st.val[c] && POP[st.cand[c]] === 1) { place(m, st, c, lowBit(st.cand[c])); moved = true; if (st.bad) return false; }
      for (const h of m.houses) {
        let once = 0, twice = 0; const cs = h.cells; for (let i = 0; i < cs.length; i++) { const x = st.cand[cs[i]]; twice |= once & x; once |= x; }
        if (once !== m.ALL) return false; let u = once & ~twice;
        while (u) { const bit = u & -u; u &= u - 1; for (let i = 0; i < cs.length; i++) if (st.cand[cs[i]] & bit) { if (!st.val[cs[i]]) { place(m, st, cs[i], lowBit(bit)); moved = true; if (st.bad) return false; } break; } }
      }
      if (!moved) for (const r of m.rules) { const e = runRule(m, r, st.cand); if (e) { for (const [c, x] of e) { st.cand[c] &= ~x; if (!st.cand[c]) return false; } moved = true; } }
      if (!moved) return true;
    }
  }
  // Counts solutions up to limit. Returns {count, sol, timedOut}.
  function search(m, vals, limit, opt) {
    opt = opt || {}; const rng = opt.rng, t0 = Date.now(), maxMs = opt.maxMs || Infinity; let nodes = opt.maxNodes || Infinity, timedOut = false; const sols = [];
    const root = newState(m, vals);
    (function go(st) {
      if (sols.length >= limit || timedOut) return; if (--nodes < 0 || Date.now() - t0 > maxMs) { timedOut = true; return; }
      if (!propagate(m, st)) return; if (!st.left) { sols.push(Array.from(st.val)); return; }
      let best = -1, bp = 99, ties = 0;
      for (let c = 0; c < m.n; c++) if (!st.val[c]) { const k = POP[st.cand[c]]; if (k < bp) { bp = k; best = c; ties = 1; if (k === 2 && !rng) break; } else if (k === bp && rng && rng() < 1 / ++ties) best = c; }
      let ds = []; for (let x = st.cand[best]; x; x &= x - 1) ds.push(lowBit(x)); if (rng) rng.shuffle(ds);
      for (const d of ds) { const t = copyState(st); place(m, t, best, d); go(t); if (sols.length >= limit || timedOut) return; }
    })(root);
    return { count: sols.length, sols, timedOut };
  }

  /* ---------- solution grids ---------- */
  function patternFill(D, rng) {
    const [br, bc] = BOX[D], base = []; // valid base pattern, then shuffled
    const lines = (bands, per) => [].concat(...rng.shuffle(Array.from({ length: bands }, (_, b) => b)).map(b => rng.shuffle(Array.from({ length: per }, (_, i) => b * per + i))));
    const rows = lines(D / br, br), cols = lines(D / bc, bc), ds = rng.shuffle(Array.from({ length: D }, (_, i) => i + 1));
    for (const r of rows) for (const c of cols) base.push(ds[(bc * (r % br) + Math.floor(r / br) + c) % D]);
    return base;
  }
  function jigsawRegions(D, rng) {
    const reg = boxRegions(D), g = geometry('square', D);
    const joined = id => { const cs = []; reg.forEach((r, i) => { if (r === id) cs.push(i); }); const seen = new Set([cs[0]]), q = [cs[0]]; while (q.length) for (const k of g.orth[q.pop()]) if (reg[k] === id && !seen.has(k)) { seen.add(k); q.push(k); } return seen.size === cs.length; };
    let done = 0;
    for (let t = 0; t < 4000 && done < 90; t++) {
      const a = rng.int(g.n), near = g.orth[a].filter(k => reg[k] !== reg[a]); if (!near.length) continue;
      const A = reg[a], B = reg[rng.pick(near)];
      const back = []; reg.forEach((r, i) => { if (r === B && i !== a && g.orth[i].some(k => reg[k] === A && k !== a)) back.push(i); }); if (!back.length) continue;
      const b = rng.pick(back); reg[a] = B; reg[b] = A;
      if (joined(A) && joined(B)) done++; else { reg[a] = A; reg[b] = B; }
    }
    return reg;
  }

  /* ---------- clue makers (always derived from a finished solution) ---------- */
  function makeClues(kind, g, sol, rng, lvl, used) {
    const D = g.D, out = [], n = g.n;
    const edges = new Set();
    const crosses = (a, b) => { const [r1, c1] = g.rc[a], [r2, c2] = g.rc[b]; if (r1 === r2 || c1 === c2) return false; const p = g.idx(r1, c2), q = g.idx(r2, c1); return edges.has(Math.min(p, q) * n + Math.max(p, q)); };
    const selfCross = (path, a, b) => { const [r1, c1] = g.rc[a], [r2, c2] = g.rc[b]; if (r1 === r2 || c1 === c2) return false; const i = path.indexOf(g.idx(r1, c2)), j = path.indexOf(g.idx(r2, c1)); return i >= 0 && j >= 0 && Math.abs(i - j) === 1; };
    const grow = (start, max, ok) => { const path = [start]; while (path.length < max) { const last = path[path.length - 1]; const o = g.around[last].filter(q => !used.has(q) && !path.includes(q) && !crosses(last, q) && !selfCross(path, last, q) && ok(path, q)); if (!o.length) break; path.push(rng.pick(o)); } return path; };
    const commit = path => { path.forEach(c => used.add(c)); for (let i = 1; i < path.length; i++) edges.add(Math.min(path[i - 1], path[i]) * n + Math.max(path[i - 1], path[i])); };
    const lines = (t, count, min, max, ok, start, fix) => {
      for (let tries = 0; tries < 400 && out.length < count; tries++) {
        const s = rng.int(n); if (used.has(s) || (start && !start(sol[s]))) continue;
        let p = grow(s, min + rng.int(max - min + 1), ok); if (fix) p = fix(p); if (!p || p.length < min) continue; commit(p); out.push({ t, c: p });
      }
    };
    const last = p => sol[p[p.length - 1]];
    switch (kind) {
      case 'cage': {
        const own = new Int32Array(n).fill(-1), cages = [], big = 3 + (lvl > 0) + (lvl > 1);
        for (const s of rng.shuffle(Array.from({ length: n }, (_, i) => i))) {
          if (own[s] >= 0) continue; const cg = [s], want = 2 + rng.int(big - 1); own[s] = cages.length;
          while (cg.length < want) { const o = []; for (const c of cg) for (const q of g.orth[c]) if (own[q] < 0 && !cg.some(k => sol[k] === sol[q])) o.push(q); if (!o.length) break; const q = rng.pick(o); own[q] = cages.length; cg.push(q); }
          cages.push(cg);
        }
        cages.forEach((cg, i) => { if (cg.length !== 1) return; for (const q of g.orth[cg[0]]) { const T = cages[own[q]]; if (own[q] !== i && T.length < 5 && !T.some(k => sol[k] === sol[cg[0]])) { own[cg[0]] = own[q]; T.push(cg[0]); cages[i] = []; return; } } });
        for (const cg of cages) if (cg.length) out.push({ t: 'cage', c: cg.sort((a, b) => a - b), s: cg.reduce((s, k) => s + sol[k], 0) });
        break;
      }
      case 'thermo': lines('thermo', 6, 3, 6, (p, q) => sol[q] > last(p) && sol[q] - last(p) <= 4, v => v <= 4); break;
      case 'whisper': lines('whisper', 6, 3, 7, (p, q) => Math.abs(sol[q] - last(p)) >= 5, v => v !== 5); break;
      case 'dutch': lines('dutch', 6, 3, 7, (p, q) => Math.abs(sol[q] - last(p)) >= 4); break;
      case 'renban': lines('renban', 6, 3, 5, (p, q) => { const v = p.map(k => sol[k]); return !v.includes(sol[q]) && Math.max(...v, sol[q]) - Math.min(...v, sol[q]) <= 4; }, null, p => { while (p.length >= 3) { const v = p.map(k => sol[k]); if (Math.max(...v) - Math.min(...v) === p.length - 1) return p; p.pop(); } return null; }); break;
      case 'between': lines('between', 6, 3, 6, (p, q) => p.length === 1 ? sol[q] !== sol[p[0]] : true, v => v <= 4 || v >= 6, p => { while (p.length >= 3) { const a = sol[p[0]], b = sol[p[p.length - 1]], lo = Math.min(a, b), hi = Math.max(a, b); if (p.slice(1, -1).every(k => sol[k] > lo && sol[k] < hi)) return p; p.pop(); } return null; }); break;
      case 'pal':
        for (let t = 0; t < 600 && out.length < 6; t++) {
          const c0 = rng.int(n); if (used.has(c0)) continue; let path = [c0];
          const want = 5 + 2 * rng.int(2);
          while (path.length < want) {
            const a = path[0], b = path[path.length - 1], opts = [];
            for (const x of g.around[a]) for (const y of g.around[b]) if (x !== y && sol[x] === sol[y] && !used.has(x) && !used.has(y) && !path.includes(x) && !path.includes(y) && !crosses(a, x) && !crosses(b, y) && !selfCross(path, a, x) && !selfCross([...path, x], b, y)) opts.push([x, y]);
            if (!opts.length) break; const [x, y] = rng.pick(opts); path = [x, ...path, y];
          }
          if (path.length >= 3) { commit(path); out.push({ t: 'pal', c: path }); }
        }
        break;
      case 'arrow':
        for (let t = 0; t < 500 && out.length < 8; t++) {
          const o = rng.int(n); if (used.has(o) || sol[o] < 3) continue;
          const p = grow(o, 5, (path, q) => path.slice(1).reduce((s, k) => s + sol[k], 0) + sol[q] <= sol[o]);
          let s = 0, cut = 0; for (let i = 1; i < p.length; i++) { s += sol[p[i]]; if (s === sol[o]) cut = i; } if (cut < 2) continue;
          const c = p.slice(0, cut + 1); commit(c); out.push({ t: 'arrow', c });
        }
        break;
      case 'kropki': case 'xv': case 'gt': {
        const reg = boxRegions(D);
        for (let a = 0; a < n; a++) for (const b of g.orth[a]) if (b > a) {
          const x = sol[a], y = sol[b];
          if (kind === 'gt') { if (reg[a] === reg[b]) out.push({ t: 'gt', c: x < y ? [a, b] : [b, a] }); }
          else if (kind === 'xv') { if (x + y === 10) out.push({ t: 'x', c: [a, b] }); else if (x + y === 5) out.push({ t: 'v', c: [a, b] }); }
          else { const w = Math.abs(x - y) === 1, k = x === 2 * y || y === 2 * x; if (k) out.push({ t: 'kb', c: [a, b] }); else if (w) out.push({ t: 'kw', c: [a, b] }); }
        }
        break;
      }
      case 'parity': { const odd = [], even = []; for (let i = 0; i < n; i++) if (rng() < 0.36) (sol[i] % 2 ? odd : even).push(i); out.push({ t: 'odd', c: odd }, { t: 'even', c: even }); break; }
      case 'quad': { const taken = new Set(); for (let t = 0; t < 200 && out.length < 11; t++) { const r = rng.int(D - 1), c = rng.int(D - 1), k = r * D + c; if ([k, k - 1, k + 1, k - D, k + D].some(x => taken.has(x))) continue; taken.add(k); const cs = [k, k + 1, k + D, k + D + 1], ds = rng.shuffle([...new Set(cs.map(q => sol[q]))]).slice(0, 2 + rng.int(3)).sort((a, b) => a - b); out.push({ t: 'quad', c: cs, d: ds }); } break; }
      case 'sand': for (let i = 0; i < D; i++) for (const c of [Array.from({ length: D }, (_, j) => i * D + j), Array.from({ length: D }, (_, j) => j * D + i)]) { const v = c.map(k => sol[k]), a = v.indexOf(1), b = v.indexOf(D); out.push({ t: 'sand', c, s: v.slice(Math.min(a, b) + 1, Math.max(a, b)).reduce((x, y) => x + y, 0) }); } break;
      case 'sky': for (let i = 0; i < D; i++) { const row = Array.from({ length: D }, (_, j) => i * D + j), col = Array.from({ length: D }, (_, j) => j * D + i); for (const c of [row, row.slice().reverse(), col, col.slice().reverse()]) { if (rng() < 0.25) continue; let t = 0, s = 0; for (const k of c) if (sol[k] > t) { t = sol[k]; s++; } out.push({ t: 'sky', c, s }); } } break;
      case 'lk': {
        const all = [];
        for (let i = 0; i < D; i++) for (const [r0, c0, dr, dc] of [[0, i, 1, 1], [0, i, 1, -1], [D - 1, i, -1, 1], [D - 1, i, -1, -1], [i, 0, 1, 1], [i, 0, -1, 1], [i, D - 1, 1, -1], [i, D - 1, -1, -1]]) { const c = []; for (let r = r0, q = c0; g.idx(r, q) >= 0; r += dr, q += dc) c.push(g.idx(r, q)); if (c.length >= 3) all.push(c); }
        const spots = new Set(), sets = new Set();
        for (const c of rng.shuffle(all)) { if (out.length >= 16) break; const [r1, c1] = g.rc[c[0]], [r2, c2] = g.rc[c[1]], spot = (2 * r1 - r2) + ',' + (2 * c1 - c2), key = Math.min(c[0], c[c.length - 1]) + '-' + Math.max(c[0], c[c.length - 1]); if (spots.has(spot) || sets.has(key)) continue; spots.add(spot); sets.add(key); out.push({ t: 'lk', c, s: c.reduce((s, k) => s + sol[k], 0) }); }
        break;
      }
    }
    return out;
  }

  /* ---------- generator ---------- */
  function generate(variantId, level, seed, onProgress) {
    const v = VBY[variantId]; if (!v) throw new Error('Unknown puzzle type');
    level = Math.max(0, Math.min(v.levels[v.levels.length - 1], level | 0));
    const tech = v.big || v.size === 12 ? [1, 1, 2, 2, 2][level] : v.size < 9 ? [1, 1, 2, 3, 3][level] : [1, 1, 2, 3, 4][level];
    const wantL = tech;
    const tries = v.id === 'nonconsecutive' ? [1, 1, 5, 8, 8][level] : v.big ? [1, 1, 4][level] : v.size !== 9 ? [1, 1, 8][level] : [1, 1, 10, 24, 36][level];
    let best = null;
    for (let a = 0; a < tries; a++) {
      if (onProgress) onProgress(a / tries);
      const p = attempt(v, level, tech, makeRng(seed + '#' + a), f => onProgress && onProgress((a + f) / tries));
      if (!p) continue;
      if (!best || p.rank > best.rank || (p.rank === best.rank && p.score > best.score)) best = p;
      if (p.rank >= wantL) break;
    }
    // Rare: every attempt hit an unlucky fill. Try fresh seeds before giving up.
    for (let a = 0; !best && a < 20; a++) best = attempt(v, level, tech, makeRng(seed + '!' + a));
    if (!best) throw new Error('Could not build this puzzle. Please try again.');
    best.seed = String(seed); best.asked = level; return best;
  }
  function attempt(v, level, tech, rng, prog) {
    const D = v.size, layout = v.layout || 'square', g = geometry(layout, D);
    let glob = v.glob, clues = v.clues, title;
    if (v.fusion) { const f = rng.pick(FUSIONS); glob = f[0]; clues = f[1]; }
    const p = { v: 1, variant: v.id, size: D, cons: glob.map(t => ({ t })) };
    if (layout !== 'square') p.layout = layout;
    let sol = null;
    if (D > 9 || (!v.jig && !glob.length && layout === 'square')) sol = patternFill(D, rng);
    else for (let t = 0; t < 40 && !sol; t++) { if (v.jig) p.regions = jigsawRegions(D, rng); const r = search(buildModel(p), new Array(g.n).fill(0), 1, { rng, maxNodes: 400 }); if (r.count) sol = r.sols[0]; }
    if (!sol) return null;
    const used = new Set();
    for (const k of clues) p.cons.push(...makeClues(k, g, sol, rng, level, used));
    const m = buildModel(p), vals = sol.slice();
    const rich = clues.length > 0, floor = Math.round(g.n * (v.layout ? [0.5, 0.42, 0.2] : v.big ? [0.52, 0.46, 0.4] : D === 12 ? [0.5, 0.42, 0.36, 0.3, 0.26] : rich ? [0.34, 0.2, 0, 0, 0] : D < 9 ? [0.5, 0.4, 0, 0, 0] : [0.48, 0.38, 0, 0, 0])[level]);
    // dig in half-turn symmetric pairs
    const order = [], seen = new Set();
    for (const c of rng.shuffle(Array.from({ length: g.n }, (_, i) => i))) { if (seen.has(c)) continue; const q = g.idx(g.R - 1 - g.rc[c][0], g.C - 1 - g.rc[c][1]); seen.add(c); seen.add(q); order.push(c === q ? [c] : [c, q]); }
    let left = g.n; const chunk = v.big ? 3 : 1;
    const test = (cells, lim) => { const keep = cells.map(c => vals[c]); cells.forEach(c => { vals[c] = 0; }); if (solveLogic(m, vals, lim).ok) { left -= cells.length; return true; } cells.forEach((c, i) => { vals[c] = keep[i]; }); return false; };
    for (let i = 0; i < order.length && left > floor; i += chunk) {
      if (prog && i % 6 === 0) prog(i / order.length);
      const grp = order.slice(i, i + chunk);
      if (chunk > 1 && test([].concat(...grp), tech)) continue;
      for (const pr of grp) if (left > floor) test(pr, tech);
    }
    // Hard and above on 9x9: also try single cells so the tougher technique is really needed.
    if (level >= 2 && !v.big && D <= 9) for (const [c, q] of order) for (const k of q === undefined ? [c] : [c, q]) if (vals[k]) test([k], tech);
    const r = solveLogic(m, vals, 4); if (!r.ok) return null;
    p.givens = vals; p.sol = sol; p.score = r.score; p.rank = r.level; p.tech = r.used;
    p.level = gradeOf(r, level, v); return p;
  }
  function gradeOf(r, asked, v) { return r.level >= 4 ? 4 : r.level === 3 ? 3 : r.level === 2 ? 2 : Math.min(asked, 1); }

  /* ---------- wording ---------- */
  const cellName = (g, c) => 'R' + (g.rc[c][0] + 1) + 'C' + (g.rc[c][1] + 1);
  const list = a => a.length < 2 ? a.join('') : a.slice(0, -1).join(', ') + ' and ' + a[a.length - 1];
  const names = (g, cs) => cs.length > 6 ? cs.length + ' cells' : list(cs.map(c => cellName(g, c)));
  const houseName = h => ({ row: 'row ' + (h.i + 1), col: 'column ' + (h.i + 1), box: 'box ' + (h.i + 1), region: 'this region', diag: 'the diagonal', window: 'the window', position: 'this set of matching positions' })[h.kind];
  function elimText(g, e) { const by = new Map(); for (const [c, x] of e) by.set(x, (by.get(x) || []).concat(c)); const parts = [...by].map(([x, cs]) => list(digits(x)) + ' from ' + names(g, cs)); return parts.length > 4 ? 'several candidates from ' + e.length + ' cells' : parts.join('; '); }
  function explain(m, s) {
    const g = m.g, d = digits(s.digits), D = list(d), h = s.house && houseName(s.house); let body = '', nudge = '';
    const cut = s.elims ? ' Remove ' + elimText(g, s.elims) + '.' : '';
    switch (s.tech) {
      case 'full': nudge = 'Look at ' + h + '. It’s nearly finished.'; body = 'Only one cell is empty in ' + h + ', and the missing digit is ' + D + '.'; break;
      case 'hidden1': nudge = 'Where can ' + D + ' go in ' + h + '?'; body = 'In ' + h + ', ' + cellName(g, s.place[0]) + ' is the only cell that can still hold ' + D + '.'; break;
      case 'naked1': nudge = 'One cell has a single option left. Try near ' + cellName(g, s.place[0]) + '.'; body = 'Every other digit is ruled out for ' + cellName(g, s.place[0]) + ', so it must be ' + D + '.'; break;
      case 'rule': nudge = 'Use this rule: ' + CON_RULE[s.rule.t]; body = CON_RULE[s.rule.t] + (s.rule.s !== undefined ? ' The clue here is ' + s.rule.s + '.' : '') + cut; break;
      case 'innie': nudge = 'Add up the cages in ' + s.rule.region + '.'; body = 'Each full row, column or box adds up to 45. Adding the cages around ' + s.rule.region + ' leaves ' + names(g, s.cells) + ' with a total of ' + s.rule.s + '.' + cut; break;
      case 'locked': nudge = 'Look at where ' + D + ' can go in ' + h + '.'; body = 'In ' + h + ', ' + D + ' must be in ' + names(g, s.cells) + '. Any cell that sees all of them can’t be ' + D + '.' + cut; break;
      case 'pair': case 'triple': case 'quad4': nudge = 'A few cells in ' + h + ' share the same few digits.'; body = names(g, s.cells) + ' in ' + h + ' can only contain ' + D + ' between them, so those digits are used up there.' + cut; break;
      case 'hpair': case 'htriple': nudge = 'Some digits in ' + h + ' only fit in the same few cells.'; body = 'In ' + h + ', ' + D + ' only fit in ' + names(g, s.cells) + ', so nothing else can go in those cells.' + cut; break;
      case 'xwing': case 'swordfish': case 'jellyfish': { const b = s.base === 'row' ? 'rows' : 'columns', o = s.base === 'row' ? 'columns' : 'rows'; nudge = 'Follow digit ' + D + ' across the ' + b + '.'; body = 'In ' + b + ' ' + list(s.lines.map(x => x + 1)) + ', every ' + D + ' falls in the same ' + s.lines.length + ' ' + o + '. Those ' + o + ' have no room for another ' + D + '.' + cut; break; }
      case 'turbot': nudge = 'Look for two places where ' + D + ' has just two options.'; body = 'Two pairs for ' + D + ' are linked: ' + cellName(g, s.cells[1]) + ' and ' + cellName(g, s.cells[2]) + ' can’t both be ' + D + ', so at least one of ' + cellName(g, s.cells[0]) + ' and ' + cellName(g, s.cells[3]) + ' is.' + cut; break;
      case 'xywing': case 'xyzwing': nudge = 'Start from the cell ' + cellName(g, s.cells[0]) + '.'; body = 'Whatever ' + cellName(g, s.cells[0]) + ' turns out to be, one of ' + names(g, s.tech === 'xyzwing' ? s.cells : s.cells.slice(1)) + ' becomes ' + D + '.' + cut; break;
      case 'color': nudge = 'Chain together the pairs for ' + D + '.'; body = s.clash ? 'Colour the linked pairs for ' + D + ' alternately. ' + cellName(g, s.clash[0]) + ' and ' + cellName(g, s.clash[1]) + ' get the same colour but see each other, so that colour is false.' + cut : 'Colour the linked pairs for ' + D + ' alternately. One colour is true, so a cell that sees both colours can’t be ' + D + '.' + cut; break;
      case 'xychain': nudge = 'Link cells that have two candidates each, starting at ' + cellName(g, s.cells[0]) + '.'; body = 'Follow the two-candidate cells ' + s.cells.map(c => cellName(g, c)).join(' → ') + '. One end of the chain must be ' + D + '.' + cut; break;
      case 'contra': nudge = 'Try testing a candidate in ' + cellName(g, s.cells[0]) + '.'; body = 'If ' + cellName(g, s.cells[0]) + ' were ' + D + ', the easy moves that follow would break the puzzle. So it isn’t ' + D + '.'; break;
    }
    if (s.place) body += ' Place ' + digit(s.place[1]) + ' in ' + cellName(g, s.place[0]) + '.';
    return { title: s.tech === 'rule' ? CON_NAME[s.rule.t] : TECH[s.tech].n, nudge, body };
  }

  /* ---------- hints: the shortest useful chain that ends in a placement ---------- */
  function hint(p, vals, elim) {
    const m = buildModel(p);
    if (p.sol) {
      const wrong = []; for (let i = 0; i < m.n; i++) if (vals[i] && vals[i] !== p.sol[i]) wrong.push(i);
      if (wrong.length) return { kind: 'wrong', cells: wrong };
      const lost = []; if (elim) for (let i = 0; i < m.n; i++) if (!vals[i] && elim[i] >> (p.sol[i] - 1) & 1) lost.push(i);
      if (lost.length) return { kind: 'lost', cells: lost };
    }
    const st = newState(m, vals, elim); if (!st.left) return { kind: 'done' };
    const steps = [];
    while (st.left && !st.bad && steps.length < 400) { const s = nextStep(m, st, 5); if (!s) break; s.i = steps.length; steps.push(s); applyStep(m, st, s); if (s.place) break; }
    const end = steps[steps.length - 1];
    if (!end || !end.place) {
      if (!p.sol || st.bad) return { kind: 'stuck' };
      // Only reachable on imported or hand-made puzzles beyond the known techniques: say so and give one answer.
      let c = -1; for (let i = 0; i < m.n; i++) if (!st.val[i] && (c < 0 || POP[st.cand[i]] < POP[st.cand[c]])) c = i;
      const d = p.sol[c] - 1; return { kind: 'ok', steps: [{ tech: 'answer', title: 'Beyond the techniques', nudge: 'This spot needs deeper trial and error than any technique in Varidoku. Start from ' + cellName(m.g, c) + ', which has the fewest options.', body: 'None of the techniques in Varidoku can move this puzzle forward, so here is an answer from the solution: ' + cellName(m.g, c) + ' is ' + digit(d) + '.', cells: [c], elims: [], place: [c, d], digits: 1 << d }] };
    }
    // walk back: keep only the eliminations the final move depends on
    const keep = new Set([end.i]), q = [end];
    while (q.length) {
      const s = q.pop(), cells = new Set(s.uses), mask = s.useMask;
      for (let i = 0; i < s.i; i++) { const e = steps[i]; if (keep.has(i) || !e.elims) continue; if (e.elims.some(([c, x]) => cells.has(c) && (!mask || s.tech === 'hpair' || s.tech === 'htriple' ? true : x & mask))) { keep.add(i); q.push(e); } }
    }
    const chain = steps.filter(s => keep.has(s.i)).map(s => { const t = explain(m, s); return { tech: s.tech, title: t.title, nudge: t.nudge, body: t.body, cells: s.cells, elims: s.elims || [], place: s.place, digits: s.digits }; });
    return { kind: 'ok', steps: chain };
  }

  /* ---------- trainer: a real position where the technique is the next move ---------- */
  function drill(tech, seed) {
    const L = TECH[tech].l, vid = tech === 'innie' ? 'killer' : 'classic', own = ORDER.find(o => o[0] === tech)[1];
    for (let a = 0; a < 250; a++) {
      const p = attempt(VBY[vid], [0, 1, 2, 3, 4][Math.min(4, L)], Math.max(1, L), makeRng(seed + ':' + a)); if (!p) continue;
      const m = buildModel(p), st = newState(m, p.givens); let n = 0;
      while (st.left && !st.bad) {
        // harder techniques: once the singles run out, see whether this one applies right now
        let s = L > 1 ? nextStep(m, st, 1) || own(m, st) || nextStep(m, st, 4) : nextStep(m, st, 4); if (!s || st.bad) break;
        if (s.tech === tech && (L > 1 || n > 6)) { const t = explain(m, s); return { puzzle: p, vals: Array.from(st.val), cand: Array.from(st.cand), step: { tech, title: t.title, nudge: t.nudge, body: t.body, cells: s.cells, elims: s.elims || [], place: s.place, digits: s.digits } }; }
        n++; applyStep(m, st, s);
      }
    }
    return null;
  }

  /* ---------- import, export, validation ---------- */
  function sanitize(raw) {
    if (!raw || typeof raw !== 'object') throw new Error('That isn’t a Varidoku puzzle.');
    const size = raw.size | 0; if (!BOX[size]) throw new Error('This grid size isn’t supported.');
    const layout = raw.layout === 'samurai' && size === 9 ? 'samurai' : 'square', g = geometry(layout, size);
    const p = { v: 1, variant: VBY[raw.variant] ? raw.variant : 'custom', size, cons: [] }; if (layout === 'samurai') p.layout = layout;
    if (typeof raw.name === 'string') p.name = raw.name.replace(/[^\p{L}\p{N} .,'!?&()-]/gu, '').slice(0, 40);
    if (!Array.isArray(raw.givens) || raw.givens.length !== g.n) throw new Error('The puzzle code is incomplete.');
    p.givens = raw.givens.map(x => { const k = Number(x); return Number.isInteger(k) && k >= 0 && k <= size ? k : 0; });
    if (raw.regions) { const r = raw.regions; if (!Array.isArray(r) || r.length !== g.n || layout !== 'square') throw new Error('The regions in this puzzle aren’t valid.'); const cnt = new Array(size).fill(0); r.forEach(x => { if (Number.isInteger(x) && x >= 0 && x < size) cnt[x]++; }); if (cnt.some(x => x !== size)) throw new Error('The regions in this puzzle aren’t valid.'); p.regions = r.slice(); }
    if (raw.cons && !Array.isArray(raw.cons)) throw new Error('The rules in this puzzle aren’t valid.');
    for (const c of (raw.cons || []).slice(0, 400)) { const e = checkCon(c, g, size, layout); if (typeof e === 'string') throw new Error(e); if (e) p.cons.push(e); }
    return p;
  }
  function checkCon(c, g, D, layout) {
    if (!c || typeof c !== 'object') return null;
    if (GLOBALS.includes(c.t)) { if (layout !== 'square' || (c.t === 'windoku' && D !== 9) || (c.t === 'disjoint' && !BOX[D])) return 'That rule doesn’t fit this grid.'; return { t: c.t }; }
    if (!LOCALS.includes(c.t) || !Array.isArray(c.c)) return 'This puzzle uses a rule Varidoku doesn’t know.';
    const cs = c.c.map(Number); if (cs.some(k => !Number.isInteger(k) || k < 0 || k >= g.n) || new Set(cs).size !== cs.length) return 'A clue points outside the grid.';
    const L = cs.length, o = { t: c.t, c: cs }, adj = (a, b) => g.around[a].includes(b), nm = CON_NAME[c.t];
    const maxes = { cage: Math.min(D, 9), renban: Math.min(D, 7), arrow: 6, thermo: D };
    if (c.t === 'odd' || c.t === 'even') return L ? o : null;
    if (['kw', 'kb', 'x', 'v', 'gt'].includes(c.t)) return L === 2 && g.orth[cs[0]].includes(cs[1]) ? o : nm + ': pick two cells that share a side.';
    if (c.t === 'cage') { if (L > maxes.cage) return 'A cage can have up to ' + maxes.cage + ' cells.'; const s = Number(c.s) || 0; if (s < 0 || s > 136 || !Number.isInteger(s)) return 'Enter a whole number for the cage total.'; if (s) o.s = s; return o; }
    if (c.t === 'quad') { const [r, q] = [Math.min(...cs.map(k => g.rc[k][0])), Math.min(...cs.map(k => g.rc[k][1]))], want = [g.idx(r, q), g.idx(r, q + 1), g.idx(r + 1, q), g.idx(r + 1, q + 1)]; if (L !== 4 || want.some(k => !cs.includes(k))) return 'Quadruple: pick a 2×2 block of cells.'; const d = [...new Set((Array.isArray(c.d) ? c.d : []).map(Number).filter(x => Number.isInteger(x) && x > 0 && x <= D))].slice(0, 4).sort((a, b) => a - b); if (!d.length) return 'Quadruple: enter one to four digits.'; return { t: 'quad', c: want, d }; }
    if (['sand', 'sky', 'lk'].includes(c.t)) {
      if (D !== 9 && c.t !== 'lk') return nm + ' works on 9×9 grids only.'; const s = Number(c.s); if (!Number.isInteger(s) || s < 0 || s > 200 || (c.t !== 'sand' && s < 1)) return 'Enter a whole number for the clue.';
      if (L < 2) return 'Pick a full line of cells.'; const dr = g.rc[cs[1]][0] - g.rc[cs[0]][0], dc = g.rc[cs[1]][1] - g.rc[cs[0]][1], diag = dr && dc;
      for (let i = 1; i < L; i++) if (g.rc[cs[i]][0] - g.rc[cs[i - 1]][0] !== dr || g.rc[cs[i]][1] - g.rc[cs[i - 1]][1] !== dc || Math.abs(dr) > 1 || Math.abs(dc) > 1) return 'Pick a straight line of cells.';
      if (c.t === 'lk' ? !diag : (diag || L !== D)) return c.t === 'lk' ? 'Little killer: pick a diagonal, starting at the edge.' : 'Pick a whole row or column.'; o.s = s; return o;
    }
    if (L < 2) return nm + ': pick at least two cells.'; if (maxes[c.t] && L > maxes[c.t]) return nm + ' can have up to ' + maxes[c.t] + ' cells.'; if (c.t === 'between' && L < 3) return 'Between line: pick at least three cells.';
    if ((c.t === 'whisper' || c.t === 'dutch') && D !== 9) return nm + ' works on 9×9 grids only.';
    for (let i = 1; i < L; i++) if (!adj(cs[i - 1], cs[i])) return nm + ': pick cells in a connected path.';
    return o;
  }
  function parseText(txt) {
    const t = String(txt).replace(/[\s|+\-]/g, '').replace(/[.*_]/g, '0').toUpperCase(); const D = { 16: 4, 36: 6, 81: 9, 144: 12, 256: 16 }[t.length];
    if (!D) throw new Error('Paste 81 characters for a 9×9 puzzle, using 0 or . for blanks. This has ' + t.length + '.');
    const giv = [...t].map(ch => { const i = ch === '0' ? 0 : SYM.indexOf(ch) + 1; if ((ch !== '0' && i < 1) || i > D) throw new Error('“' + ch + '” isn’t a valid character for this grid.'); return i; });
    return { v: 1, variant: D === 9 ? 'classic' : { 4: 'mini4', 6: 'mini6', 12: 'jumbo12', 16: 'giant16' }[D], size: D, cons: [], givens: giv };
  }
  // Checks a hand-made or imported puzzle: solution count, then difficulty.
  function analyse(p, maxMs) {
    const m = buildModel(p), lg = solveLogic(m, p.givens, 4);
    if (lg.ok && verify(p, Array.from(lg.st.val))) return { count: 1, sol: Array.from(lg.st.val), level: gradeOf(lg, 1), score: lg.score, tech: lg.used };
    const r = search(m, p.givens, 2, { maxMs: maxMs || 12000 });
    if (r.count === 2) return { count: 2, diff: r.sols[0].map((x, i) => x !== r.sols[1][i] ? i : -1).filter(i => i >= 0) };
    if (r.timedOut) return { count: -1 }; if (!r.count) return { count: 0 };
    return { count: 1, sol: r.sols[0], level: 4, score: lg.score + 500, tech: lg.used, beyond: true };
  }
  // Independent check used by the tests and on completion: does a full grid satisfy every rule?
  function verify(p, sol) {
    const m = buildModel(p); for (const h of m.houses) { let u = 0; for (const c of h.cells) u |= 1 << (sol[c] - 1); if (u !== m.ALL) return false; }
    for (let a = 0; a < m.n; a++) for (const b of m.peers[a]) if (sol[a] === sol[b]) return false;
    const cand = Int32Array.from(sol, x => 1 << (x - 1)); for (let i = 0; i < m.n; i++) if (cand[i] & ~m.init[i]) return false;
    return !m.rules.some(r => runRule(m, r, cand));
  }
  function conflicts(m, vals) {
    const bad = new Set();
    for (let a = 0; a < m.n; a++) if (vals[a]) { if (!(m.init[a] >> (vals[a] - 1) & 1)) bad.add(a); for (const b of m.peers[a]) if (b > a && vals[b] === vals[a]) { bad.add(a); bad.add(b); } }
    for (const r of m.rules) {
      if (r.kind === 'chain') { for (let i = 1; i < r.cells.length; i++) { const a = vals[r.cells[i - 1]], b = vals[r.cells[i]]; if (a && b && !(r.T.f[a - 1] >> (b - 1) & 1)) { bad.add(r.cells[i - 1]); bad.add(r.cells[i]); } } continue; }
      if (r.cells.every(c => vals[c]) && runRule(m, r, Int32Array.from(vals, x => x ? 1 << (x - 1) : 0))) r.cells.forEach(c => bad.add(c));
    }
    return bad;
  }

  /* ---------- daily ---------- */
  function daily(dateKey, slot) {
    const day = Math.floor(Date.UTC(+dateKey.slice(0, 4), +dateKey.slice(5, 7) - 1, +dateKey.slice(8, 10)) / 864e5);
    const pool = VARIANTS.filter(v => !v.big && v.id !== 'classic' && v.size === 9);
    if (slot === 'classic') return { variant: 'classic', level: [1, 2, 1, 2, 3, 2, 3][day % 7], seed: 'daily-' + dateKey + '-classic' };
    return { variant: pool[(day * 7) % pool.length].id, level: [0, 1, 1, 2, 1, 2, 2][day % 7], seed: 'daily-' + dateKey + '-variant' };
  }

  root.VD = { POP, SYM, digit, digits, makeRng, BOX, geometry, boxRegions, buildModel, newState, place, solveLogic, nextStep, applyStep, search, generate, explain, hint, drill, sanitize, checkCon, parseText, analyse, verify, conflicts, daily, VARIANTS, VBY, LEVELS, TECH, CON_NAME, CON_RULE, PARTIAL, GLOBALS, LOCALS, cellName };
})(typeof self !== 'undefined' ? self : globalThis);
