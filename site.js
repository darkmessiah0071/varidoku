/* Change LIVE to true once the Chrome Web Store has approved the item. Before that the store page would be an error. */
const LIVE = false;
const CHROME_ID = 'higdciiimkejdecpppggdlmljefjiboi';
if (LIVE) document.querySelectorAll('[data-store]').forEach(a => { a.href = 'https://chromewebstore.google.com/detail/' + CHROME_ID; a.textContent = 'Add to Chrome'; a.classList.remove('off'); });
(function () {
  const chips = document.getElementById('chips'), host = document.getElementById('host'), rule = document.getElementById('rule'); if (!chips || !self.VD) return;
  const show = (id, b) => { try { const p = VD.generate(id, 1, 'site-' + id + Math.random()); new Board(host, p).draw({ val: p.givens, givens: p.givens }); const s = host.querySelector('svg'); s.removeAttribute('tabindex'); s.setAttribute('role', 'img'); s.setAttribute('aria-label', 'Example ' + VD.VBY[id].name + ' puzzle'); rule.textContent = [...new Set(p.cons.map(c => c.t))].map(t => VD.CON_RULE[t]).join(' ') || VD.VBY[id].blurb; chips.querySelectorAll('button').forEach(x => x.setAttribute('aria-pressed', String(x === b))); } catch (e) { rule.textContent = 'The preview couldn’t load in this browser.'; } };
  ['thermo', 'killer', 'arrow', 'jigsaw', 'whispers', 'kropki', 'sandwich', 'samurai'].forEach((id, i) => { const b = document.createElement('button'); b.textContent = VD.VBY[id].name; b.onclick = () => show(id, b); chips.append(b); if (!i) show(id, b); });
})();
