"""The whole-project map client on its rendered page, run over real map data in jsdom (not browser evidence)."""

from __future__ import annotations

import json
from pathlib import Path
import re
import shutil

import pytest

from autoform_cli.ui import landing, project_map, render, site_files
from autoform_cli.ui.graph_views import GraphView, ViewNode
from tests.dom_fixture import run_dom
from tests.explorer_fixture import build_site, run_book

_EXAMPLE = Path(__file__).resolve().parents[2] / "tests/fixtures/cabannes-thesis-project"

# Mounts the map, then gives a walk `app`, `wait`, `$`, `$$`, `emit`, `assert`, `history`, `location` and `net`.
_HARNESS = r"""
const fs = require('fs'), path = require('path'), assert = require('assert');
// Timers and animation frames wait for wait(), which runs them a round at a time in the order they were set, whatever
// their delay; nothing cancels them. matchMedia asks for reduced motion, so the camera jumps instead of flying, and
// performance.now() stays at 0, so a file that failed is never asked for again on its own.
const frames = [];
window.setTimeout = window.requestAnimationFrame = run => frames.push(run);
window.performance.now = () => 0;
window.matchMedia = () => ({matches: true});
// Every element, the map's stage included, is 1200 by 800 pixels.
window.Element.prototype.getBoundingClientRect = () => new window.DOMRect(0, 0, 1200, 800);
async function wait(rounds = 12) {
  for (let round = 0; round < rounds; round++) {
    await new Promise(resolve => setImmediate(resolve));
    for (const run of frames.splice(0)) try { run(); } catch (error) { errors.push(String(error && error.stack || error)); }
  }
}
const app = document.querySelector('[data-project-map]'), location = window.location;
const $ = selector => app.querySelector(selector), $$ = (selector, root = app) => Array.from(root.querySelectorAll(selector));
// The map's files: args.hold waits for net.release(name), args.fail fails once, and net.log lists every request.
// Anything else, such as a result's page in the book, is missing.
const data = new URL(app.dataset.map, location.href).href;
const held = new Map(args.hold ? [[args.hold, []]] : []), failing = new Set(args.fail ? [args.fail] : []);
const net = {log: [], release(name) { (held.get(name) || []).forEach(go => go()); held.delete(name); }};
window.fetch = url => {
  const href = String(url), inside = href.startsWith(data), name = inside ? href.slice(data.length) : href;
  net.log.push(name);
  if (failing.delete(name)) return window.Promise.reject(new window.TypeError('the network dropped ' + name));
  // Answered in the page's realm, as a browser's fetch answers.
  const file = path.join(args.map, name), answer = () => inside && fs.existsSync(file)
    ? {ok: true, status: 200, json: () => window.Promise.resolve(window.JSON.parse(fs.readFileSync(file, 'utf8')))}
    : {ok: false, status: 404};
  return held.has(name) ? new window.Promise(resolve => held.get(name).push(() => resolve(answer()))) : window.Promise.resolve(answer());
};
// jsdom's Back and Forward take two timer hops to reach popstate. Here they take them at once, so they land before
// the timers already waiting, such as a camera write.
function traverse(go) {
  const waiting = frames.splice(0);
  let landed = false;
  window.addEventListener('popstate', () => { landed = true; }, {once: true});
  go();
  for (let hop = 0; hop < 10 && !landed; hop++) frames.splice(0).forEach(run => run());
  assert(landed, 'Back or Forward reached no popstate');
  frames.unshift(...waiting);
}
const history = {back: () => traverse(() => window.history.back()), forward: () => traverse(() => window.history.forward()),
  get length() { return window.history.length; }};
// jsdom has no PointerEvent: a pointer event is a mouse event carrying the pointer's id and type.
function emit(node, type, {pointerId, pointerType, ...init} = {}) {
  const Kind = type === 'wheel' ? window.WheelEvent : type.startsWith('key') ? window.KeyboardEvent
    : type === 'focus' || type === 'blur' ? window.FocusEvent : /^(click|mouse|pointer)/.test(type) ? window.MouseEvent : window.Event;
  const event = new Kind(type, {bubbles: Kind !== window.FocusEvent, cancelable: true, ...init});
  if (type.startsWith('pointer')) Object.assign(event, {pointerId, pointerType});
  node.dispatchEvent(event);
  return event;
}
// Type a query into the search box as a reader does; open() also takes the first hit with Enter.
async function find(query) {
  const search = $('.pm-search').querySelector('input');
  search.value = query; emit(search, 'focus'); emit(search, 'input'); await wait(20); emit(search, 'input'); await wait(5);
  return search;
}
async function open(query) { const search = await find(query); emit(search, 'keydown', {key: 'Enter'}); await wait(40); return search; }
// A press and a release in place, which the map reads as a click.
async function press(node, init = {}) {
  emit(node, 'pointerdown', {button: 0, pointerId: 1, ...init}); emit(node, 'pointerup', {button: 0, pointerId: 1, ...init}); await wait(40);
}
eval(args.before);
load(args.bundle);
await wait(20);
"""


def _library(
    tmp_path: Path, *, captions: dict[str, str] | None = None, tracks_lean: bool = True,
    informal: tuple[tuple[str, str], ...] = (),
) -> Path:
    records: list[dict[str, object]] = [
        {"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False},
        {"id": "Algebra", "kind": "scope", "title": "Algebra", "parent": "roadmap", "result": False, "area": "Algebra"},
        {"id": "Algebra/groups", "kind": "scope", "title": "Groups", "parent": "Algebra", "result": False, "navigation": "module"},
        {"id": "Analysis", "kind": "scope", "title": "Analysis", "parent": "roadmap", "result": False, "area": "Analysis"},
        {"id": "Analysis/series", "kind": "scope", "title": "Series", "parent": "Analysis", "result": False, "navigation": "module"},
    ]
    results = [
        ("Algebra/groups/lagrange", "Algebra/groups", "Lagrange's theorem", "Subgroup.card_dvd", "fully_proved"),
        ("Algebra/groups/cauchy", "Algebra/groups", "Cauchy's theorem", "exists_prime_orderOf", "can_prove"),
        ("Analysis/series/abel", "Analysis/series", "Abel summation for $\\mathbb{R}$", "abel_summation", "planned"),
    ]
    for node_id, parent, title, lean, status in results:
        records.append({"id": node_id, "kind": "node", "title": title, "parent": parent, "result": True, "status": status,
                        "lean": lean, "summary": f"{title} holds.", "route": f"../roadmap/{parent}/index.html#{node_id.rsplit('/', 1)[1]}",
                        "fully_proved": status == "fully_proved"})
        if captions and node_id in captions:
            records[-1]["caption"] = captions[node_id]
    relations = [("Algebra/groups/cauchy", "Algebra/groups/lagrange", 1, 0), ("Analysis/series/abel", "Algebra/groups/lagrange", 0, 1)]
    files = project_map.build_project_map(records, relations, tracks_lean=tracks_lean, informal=informal)
    project_map.write_project_map(tmp_path / "map", files)
    return tmp_path / "map"


def _walk(tmp_path: Path, script: str, map_dir: Path | None = None, *,
          hash: str = "", hold: str = "", fail: str = "", before: str = "") -> str:
    """Run ``script`` on the rendered map page, opened at ``hash``, over the map at ``map_dir``.

    ``hold`` names a data file held until the script calls ``net.release``, and ``fail`` one whose first request fails.
    ``before`` runs ahead of the map's script.
    """
    assets = dict(render._map_assets("Library"))
    bundle = tmp_path / "project-map.js"
    bundle.write_text(assets[site_files.MAP_SCRIPT], encoding="utf-8")
    args = {"bundle": str(bundle), "map": str(map_dir or _library(tmp_path)), "hold": hold, "fail": fail, "before": before}
    url = "https://blueprint.example.invalid/" + site_files.MAP_PAGE + hash
    return run_dom(_HARNESS + script, page=assets[site_files.MAP_PAGE], url=url, args=args)


def test_overview_search_arrival_pivot_back_and_whole_project(tmp_path: Path) -> None:
    _walk(tmp_path, r"""
      // Opening shows every region, each with its title and size.
      const labels = $$('.pm-part').map(node => node.getAttribute('aria-label'));
      assert(labels.includes('Algebra, 2 results, 50% fully proved, 1 used elsewhere') && labels.includes('Analysis, 1 results, 0% fully proved'),
        labels.join('; '));
      // A Lean name reaches its theorem directly, with its statement and Lean name in the reading pane.
      const search = await find('Subgroup.card_dvd');
      assert.strictEqual($$('.pm-hit').length, 1);
      emit(search, 'keydown', {key: 'Enter'}); await wait(40);
      const reader = $('.pm-reader');
      assert.strictEqual(reader.querySelector('h2').textContent, "Lagrange's theorem");
      assert.strictEqual(reader.querySelector('.pm-lean').querySelector('code').textContent, 'Subgroup.card_dvd');
      assert.strictEqual(location.hash, '#result=' + encodeURIComponent('Algebra/groups/lagrange'));
      // It lists what uses it, inside and outside its part; the selection lights those links.
      const usedBy = reader.querySelectorAll('.pm-list');
      const names = $$('button', usedBy[usedBy.length - 1]).map(b => b.querySelector('span').textContent).sort();
      assert.deepStrictEqual(names, ['Abel summation for ℝ', "Cauchy's theorem"]);
      // Its card carries its title, and the link from Cauchy's theorem, inside the part, is highlighted.
      assert($$('.pm-card').length >= 2, 'cards carry titles at this zoom');
      const route = $('path[data-key="croute:Algebra/groups/lagrange>Algebra/groups/cauchy"]');
      assert(route && route.getAttribute('class').includes('pm-involved'), 'selection highlights its links');
      // Following one pivots the focus; Back restores the previous selection.
      const cauchy = $$('button', usedBy[usedBy.length - 1]).find(b => b.textContent.includes('Cauchy'));
      emit(cauchy, 'click'); await wait(40);
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, "Cauchy's theorem");
      history.back(); await wait(40);
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, "Lagrange's theorem");
      // The whole project is one action away, and the trail names where the theorem lives.
      assert.deepStrictEqual($$('li', $('.pm-trail')).map(li => li.textContent), ['Library', 'Algebra', 'Groups', "Lagrange's theorem"]);
      emit($$('button').find(b => b.textContent === 'Whole project'), 'click'); await wait(30);
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Library');
    """)


def test_a_results_panel_lists_its_informal_links_after_the_counted_ones(tmp_path: Path) -> None:
    """Abel summation informally uses Cauchy's theorem, in another region (#387)."""
    library = _library(tmp_path, informal=(("Analysis/series/abel", "Algebra/groups/cauchy"),))
    _walk(tmp_path, r"""
      async function open(lean) {
        const search = $('.pm-search').querySelector('input');
        search.value = lean; emit(search, 'focus'); emit(search, 'input'); await wait(20);
        emit(search, 'input'); await wait(5);
        emit(search, 'keydown', {key: 'Enter'}); await wait(40);
        return $('.pm-reader');
      }
      const heads = reader => $$('h3', reader).map(h => h.textContent);
      const names = (reader, heading) => {
        const list = $$('h3', reader).find(h => h.textContent.startsWith(heading)).nextElementSibling
          .nextElementSibling;
        return $$('.pm-list button', list)
          .map(b => b.querySelector('span').textContent + '|' + b.querySelector('small').textContent);
      };
      let reader = await open('exists_prime_orderOf');
      assert.deepStrictEqual(heads(reader), ['Uses (1)', 'Used by (0)', 'Informally used by (1)']);
      // The other end lives in another region, and its row says where, with no "proof" mark.
      assert.deepStrictEqual(names(reader, 'Informally used by'), ['Abel summation for ℝ|Series']);
      // An informal list says, under its heading, that status does not count it.
      const noted = (reader, heading) => {
        const note = $$('h3', reader).find(h => h.textContent.startsWith(heading)).nextElementSibling;
        return note.matches('p.pm-empty') && /\bstatus\b/i.test(note.textContent) && /\bnot\b/i.test(note.textContent);
      };
      assert(noted(reader, 'Informally used by'));
      reader = await open('abel_summation');
      assert.deepStrictEqual(heads(reader), ['Uses (1)', 'Used by (0)', 'Informally uses (1)']);
      assert.deepStrictEqual(names(reader, 'Informally uses'), ["Cauchy's theorem|Groups"]);
      assert(noted(reader, 'Informally uses'));
      // A result with no informal link shows only the counted lists, as before.
      reader = await open('Subgroup.card_dvd');
      assert.deepStrictEqual(heads(reader), ['Uses (0)', 'Used by (2)']);
    """, library)


def test_zooming_into_a_region_opens_it_in_place(tmp_path: Path) -> None:
    _walk(tmp_path, r"""
      assert.strictEqual($$('.pm-result').length, 3, 'the opening shows every result');
      assert.deepStrictEqual($$('li', $('.pm-trail')).map(li => li.textContent), ['Library']);
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Library');
      // Zoom towards Lagrange's theorem.
      const canvas = $('.pm-stage').querySelector('svg'), card = $$('.pm-result')[0].querySelector('rect');
      const x = +card.getAttribute('x') + card.getAttribute('width') / 2, y = +card.getAttribute('y') + card.getAttribute('height') / 2;
      for (let i = 0; i < 3; i++) { emit(canvas, 'wheel', {deltaX: 0, deltaY: -320, ctrlKey: true, clientX: x, clientY: y}); await wait(4); }
      await wait(20);
      // The same page now reads Groups from inside: its results are cards with titles, and the trail says where we are.
      assert.strictEqual(location.hash, '', 'zooming is not navigation');
      assert($$('.pm-card').length >= 1, 'the result carries its title');
      assert.deepStrictEqual($$('li', $('.pm-trail')).map(li => li.textContent), ['Library', 'Algebra', 'Groups']);
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Groups');
    """)


def test_scrolling_pans_and_control_scrolling_zooms_with_focus_elsewhere(tmp_path: Path) -> None:
    _walk(tmp_path, r"""
      const search = $('.pm-search').querySelector('input'), canvas = $('.pm-stage').querySelector('svg');
      emit(search, 'focus');
      const box = () => ['x', 'y', 'width'].map(name => +$$('.pm-part')[0].querySelector('rect').getAttribute(name));
      const [x, y, w] = box();
      emit(canvas, 'wheel', {deltaX: 41, deltaY: 29, clientX: x + 5, clientY: y + 5}); await wait(20);
      const [x2, y2, w2] = box();
      assert(Math.abs(x2 - (x - 41)) < 1 && Math.abs(y2 - (y - 29)) < 1 && Math.abs(w2 - w) < 0.01, [x, y, w, x2, y2, w2].join());
      // A wheel that counts lines, not pixels, moves 25 pixels a line.
      emit(canvas, 'wheel', {deltaX: 0, deltaY: 2, deltaMode: 1, clientX: x2, clientY: y2}); await wait(20);
      assert(Math.abs(box()[1] - (y2 - 50)) < 1, box().join());
      emit(canvas, 'wheel', {deltaX: 0, deltaY: -100, ctrlKey: true, clientX: x2 + w2 / 2, clientY: y2}); await wait(20);
      assert(box()[2] > w2 * 1.1, 'a Control scroll zooms');
      assert.strictEqual(location.hash, '', 'moving the map is not navigation');
    """)


def test_zooming_into_a_gap_lands_on_the_nearest_content(tmp_path: Path) -> None:
    _walk(tmp_path, r"""
      const canvas = $('.pm-stage').querySelector('svg');
      const box = id => ['x', 'y', 'width', 'height'].map(name => +$$('.pm-part').find(n => n.getAttribute('data-part') === id).querySelector('rect').getAttribute(name));
      const a = box('Algebra'), b = box('Analysis');
      // Halfway across the gap between the two regions, whichever way they sit.
      const x = a[0] + a[2] < b[0] ? (a[0] + a[2] + b[0]) / 2 : a[0] + a[2] / 2;
      const y = a[0] + a[2] < b[0] ? a[1] + a[3] / 2 : (a[1] + a[3] + b[1]) / 2;
      for (let i = 0; i < 12; i++) { emit(canvas, 'wheel', {deltaX: 0, deltaY: -400, ctrlKey: true, clientX: x, clientY: y}); await wait(4); }
      await wait(30);
      assert($$('.pm-card').length >= 1, 'a drill ends on titled results, not between parts');
      assert(!$('.pm-hint').textContent.includes('between'), $('.pm-hint').textContent);
    """)


def _wide(tmp_path: Path) -> Path:
    """Thirty one-result topics beside a chapter twenty times their size: at the opening, each topic would be a sliver."""
    wide = tmp_path / "wide"
    records: list[dict[str, object]] = [
        {"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False},
        {"id": "Big", "kind": "scope", "title": "Topics", "parent": "roadmap", "result": False},
        {"id": "Huge", "kind": "scope", "title": "Main chapter", "parent": "roadmap", "result": False},
    ]
    for index in range(30):
        records.append({"id": f"Big/t{index:02d}", "kind": "scope", "title": f"Topic {index:02d}", "parent": "Big", "result": False})
        records.append({"id": f"Big/t{index:02d}/r", "kind": "node", "title": f"Result {index:02d}", "parent": f"Big/t{index:02d}",
                        "result": True, "status": "planned"})
    records += [{"id": f"Huge/r{index:03d}", "kind": "node", "title": f"Main {index:03d}", "parent": "Huge", "result": True,
                 "status": "fully_proved"} for index in range(600)]
    project_map.write_project_map(wide, project_map.build_project_map(records, []))
    return wide


def test_a_part_opens_at_the_scale_where_its_parts_can_be_named(tmp_path: Path) -> None:
    _walk(tmp_path, r"""
      const big = () => $$('.pm-part').find(n => n.getAttribute('data-part') === 'Big');
      const titles = () => $$('.pm-title').map(t => t.textContent);
      // One named tile, not thirty nameless ones.
      assert(big().getAttribute('class').includes('pm-tile'), big().getAttribute('class'));
      assert(titles().includes('Topics'), titles().join('; '));
      assert(!$$('.pm-part').some(n => (n.getAttribute('data-part') || '').startsWith('Big/')), 'no topic is drawn yet');
      // The tile shows its topics faintly, where they will be, with no text but its own title.
      assert.strictEqual($$('.pm-mini').length, 30);
      assert(!$$('.pm-meta').some(t => t.textContent.includes('Topic')), 'no list of contents');
      // Closer in, it opens, and its topics carry their names.
      const r = big().querySelector('rect'), x = +r.getAttribute('x') + r.getAttribute('width') / 2, y = +r.getAttribute('y') + r.getAttribute('height') / 2;
      // Four steps, each twice as close.
      for (let i = 0; i < 4; i++) { emit($('.pm-stage').querySelector('svg'), 'wheel', {deltaX: 0, deltaY: -Math.log(2) / 0.008, ctrlKey: true, clientX: x, clientY: y}); await wait(10); }
      await wait(30);
      assert(big().getAttribute('class').includes('pm-open'), big().getAttribute('class'));
      assert(titles().filter(t => t.startsWith('Topic ')).length >= 4, titles().join('; '));
    """, _wide(tmp_path))


def test_an_empty_roadmap_says_so(tmp_path: Path) -> None:
    empty = tmp_path / "empty"
    project_map.write_project_map(empty, project_map.build_project_map(
        [{"id": "roadmap", "kind": "scope", "title": "Fresh roadmap", "parent": None, "result": False}], []))
    _walk(tmp_path, r"""
      assert($('.pm-reader').querySelector('.pm-empty').textContent.includes('no results'));
      assert.strictEqual($$('.pm-part').length, 0);
    """, empty)


def test_a_map_without_its_index_says_it_could_not_load(tmp_path: Path) -> None:
    library = _library(tmp_path)
    (library / "index.json").unlink()
    _walk(tmp_path, r"""
      assert($('.pm-reader').textContent.startsWith('The map could not load'), $('.pm-reader').textContent);
      assert($('.pm-hint').textContent.startsWith('The map could not load') && $('.pm-hint').classList.contains('pm-hint-strong'));
      assert.strictEqual($$('.pm-part').length, 0);
      // Set up all the same, so a book shows this notice and not one of its own.
      assert.strictEqual(app.dataset.pmReady, '1');
    """, library)


def test_without_search_json_the_map_still_draws_and_says_search_is_unavailable(tmp_path: Path) -> None:
    library = _library(tmp_path)
    (library / "search.json").unlink()
    _walk(tmp_path, r"""
      assert.strictEqual($$('.pm-result').length, 3, 'the regions come from index.json and their parts');
      await find('lagrange');
      assert.deepStrictEqual($$('.pm-hits li').map(li => li.textContent), ['Search is unavailable.']);
    """, library)
    # A result named by the address needs search.json to find its part: the map says something went wrong.
    _walk(tmp_path, r"""
      await wait(20);
      assert($('.pm-hint').textContent.startsWith('Something went wrong'), $('.pm-hint').textContent);
      assert($$('.pm-part').length > 0);
      // The console has the cause.
      assert.deepStrictEqual(errors.splice(0).map(error => error.split('\n')[0]), ['Error: HTTP 404 for search.json']);
    """, library, hash="#result=" + "Algebra/groups/lagrange".replace("/", "%2F"))


def test_an_address_that_moved_opens_where_it_went(tmp_path: Path) -> None:
    library = _library(tmp_path)
    search = json.loads((library / "search.json").read_text(encoding="utf-8"))
    search["moved"] = {"folders": {"Algebra/old-groups": "Algebra/groups"},
                       "pages": {"Algebra/sylow": "Algebra/groups/cauchy"}}
    (library / "search.json").write_text(json.dumps(search, ensure_ascii=False), encoding="utf-8")
    arrives = r"""
      await wait(40);
      assert.deepStrictEqual(errors.splice(0), []);
      assert.strictEqual(decodeURIComponent(location.hash), %s);
    """
    # A folder that moved opens as the part it is now, and the address names that part.
    _walk(tmp_path, arrives % json.dumps("#part=Algebra/groups"), library, hash="#part=Algebra%2Fold-groups")
    # A page goes with the nearest folder above it that moved, and a page with an entry of its own goes there.
    _walk(tmp_path, arrives % json.dumps("#result=Algebra/groups/lagrange") + r"""
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, "Lagrange's theorem");
    """, library, hash="#result=Algebra%2Fold-groups%2Flagrange")
    _walk(tmp_path, arrives % json.dumps("#result=Algebra/groups/cauchy") + r"""
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, "Cauchy's theorem");
    """, library, hash="#result=Algebra%2Fsylow")
    # A group the map made up, renumbered since, opens the part that held it; a page nothing names opens the nearest
    # part above it.
    _walk(tmp_path, arrives % json.dumps("#part=Algebra"), library, hash="#part=Algebra%2F~4")
    _walk(tmp_path, arrives % json.dumps("#part=Algebra/groups"), library, hash="#result=Algebra%2Fgroups%2Fgone")
    # A navigation the reader makes while search loads wins: the old address gives way to it.
    _walk(tmp_path, r"""
      await wait(20);
      const rect = $$('.pm-part').find(node => node.getAttribute('data-part') === 'Analysis').querySelector('rect');
      emit(rect, 'pointerdown', {button: 0, clientX: 30, clientY: 30, pointerId: 1});
      emit(rect, 'pointerup', {button: 0, clientX: 30, clientY: 30, pointerId: 1});
      await wait(40);
      net.release('search.json'); await wait(40);
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Analysis');
      assert.strictEqual(decodeURIComponent(location.hash), '#part=Algebra/old-groups');
      assert.deepStrictEqual(errors.splice(0), []);
    """, library, hash="#part=Algebra%2Fold-groups", hold="search.json")
    # Without a known part above it, the map says what it does not know, as without "moved".
    _walk(tmp_path, r"""
      await wait(40);
      assert($('.pm-hint').textContent.startsWith('Something went wrong'), $('.pm-hint').textContent);
      assert.deepStrictEqual(errors.splice(0).map(error => error.split('\n')[0]), ['Error: Unknown part Nowhere']);
    """, library, hash="#part=Nowhere")
    (library / "search.json").write_text(json.dumps({key: value for key, value in search.items() if key != "moved"}),
                                         encoding="utf-8")
    _walk(tmp_path, arrives % json.dumps("#part=Algebra"), library, hash="#part=Algebra%2Fold-groups")

def test_on_a_phone_a_world_taller_than_the_stage_opens_at_full_width_from_the_top(tmp_path: Path) -> None:
    regions = tmp_path / "regions"
    records: list[dict[str, object]] = [{"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False}]
    for k in range(24):
        records.append({"id": f"R{k}", "kind": "scope", "title": f"Region {k}", "parent": "roadmap", "result": False, "area": f"R{k}"})
        records.append({"id": f"R{k}/t", "kind": "node", "title": f"Theorem {k}", "parent": f"R{k}", "result": True, "status": "planned"})
    project_map.write_project_map(regions, project_map.build_project_map(records, []))
    _walk(tmp_path, r"""
      const boxes = () => $$('.pm-part').map(part => part.querySelector('rect')).map(rect => ['x', 'y', 'width', 'height'].map(name => +rect.getAttribute(name)));
      const edges = () => { const all = boxes(); return {left: Math.min(...all.map(b => b[0])), right: Math.max(...all.map(b => b[0] + b[2])),
        top: Math.min(...all.map(b => b[1])), bottom: Math.max(...all.map(b => b[1] + b[3]))}; };
      // The regions fill the width, margins aside, start at the top and run on below the stage, which draws only some.
      let at = edges();
      assert(Math.abs(at.left - 20) < 1 && Math.abs(at.right - 370) < 1 && Math.abs(at.top - 20) < 1, JSON.stringify(at));
      assert(at.bottom > 700 && $$('.pm-part').length < 24, JSON.stringify(at));
      // The reader scrolls down to the rest.
      const drawn = () => $$('.pm-part').map(part => part.getAttribute('data-part')), before = drawn();
      emit($('.pm-stage').querySelector('svg'), 'wheel', {deltaX: 0, deltaY: 200}); await wait(20);
      assert(edges().top < 20 && drawn().some(id => !before.includes(id)), drawn().join());
    """, regions, before="window.Element.prototype.getBoundingClientRect = () => new window.DOMRect(0, 0, 390, 700);")


def test_titles_with_tex_are_readable_on_the_map(tmp_path: Path) -> None:
    _walk(tmp_path, r"""
      await find('abel');
      const hit = $$('.pm-hit')[0];
      assert.strictEqual(hit.querySelector('.pm-hit-title').textContent, 'Abel summation for ℝ');
    """)


def test_beside_the_explorer_the_map_reads_formulas_with_the_explorers_reducer(tmp_path: Path) -> None:
    # The explorer's bundle and the map's script both carry tex-plain.js. The book runs its bundle first, so the map's
    # copy leaves the reducer already on window in place.
    explorer = Path(render.__file__).with_name("assets") / "blueprint-explorer.min.js"
    before = (f"load({json.dumps(str(explorer))}); const explorerMath = window.AutoformTexPlain.math;"
              " window.AutoformTexPlain.math = tex => '<' + explorerMath(tex) + '>';")
    _walk(tmp_path, r"""
      await find('abel');
      assert.strictEqual($$('.pm-hit')[0].querySelector('.pm-hit-title').textContent, 'Abel summation for <ℝ>');
    """, before=before)


def test_list_entries_with_formulas_go_to_the_sites_mathjax_a_list_at_a_time(tmp_path: Path) -> None:
    library = tmp_path / "lists"
    project_map.write_project_map(library, project_map.build_project_map([
        {"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False},
        {"id": "Algebra", "kind": "scope", "title": "Algebra", "parent": "roadmap", "result": False, "area": "Algebra"},
        {"id": "Analysis", "kind": "scope", "title": "Analysis", "parent": "roadmap", "result": False, "area": "Analysis"},
        {"id": "Algebra/lagrange", "kind": "node", "title": "Lagrange's theorem", "parent": "Algebra", "result": True,
         "status": "planned", "lean": "Subgroup.card_dvd"},
        {"id": "Analysis/abel", "kind": "node", "title": r"Abel summation for $\mathbb{R}$", "parent": "Analysis",
         "result": True, "status": "planned"},
    ], [("Algebra/lagrange", "Analysis/abel", 1, 0)]))
    _walk(tmp_path, r"""
      const asked = [], R = ['\\(\\mathbb{R}\\)'];
      window.AutoformMath = {refresh: root => { asked.push(root); return Promise.resolve(true); }};
      const formulas = node => $$('.arithmatex', node).map(span => span.textContent);
      // Picked, Analysis lists the result it exports most, and MathJax gets that list.
      const rect = $$('.pm-part').find(node => node.getAttribute('data-part') === 'Analysis').querySelector('rect');
      await press(rect);
      const most = $('.pm-reader').querySelector('.pm-more .pm-list');
      assert.deepStrictEqual(formulas(most), R);
      assert(asked.includes(most), 'the Most-used list goes to MathJax');
      // So do the search hits, as one list.
      const search = $('.pm-search').querySelector('input');
      await find('abel');
      assert.deepStrictEqual(formulas($('.pm-hits')), R);
      assert(asked.includes($('.pm-hits')) && !asked.some(root => root.closest && root.closest('.pm-hit')), 'one pass for the hits');
      // And so does the list of what Lagrange's theorem uses.
      search.value = 'Subgroup.card_dvd'; emit(search, 'input'); await wait(5);
      emit(search, 'keydown', {key: 'Enter'}); await wait(40);
      const uses = $('.pm-reader').querySelector('.pm-list');
      assert.deepStrictEqual(formulas(uses), R);
      assert(asked.some(root => root.contains(uses)), 'the Uses list goes to MathJax');
    """, library)


def test_escaped_braces_and_norm_bars_stay_in_titles(tmp_path: Path) -> None:
    braces = tmp_path / "braces"
    project_map.write_project_map(braces, project_map.build_project_map([
        {"id": "roadmap", "kind": "scope", "title": "Notes", "parent": None, "result": False},
        {"id": "set", "kind": "node", "title": r"Braces of $\{$not, and, or$\}$", "parent": "roadmap", "result": True,
         "status": "planned"},
        {"id": "union", "kind": "node", "title": r"Braces of Γ ∪ $\{\gamma\}$", "parent": "roadmap", "result": True,
         "status": "planned"},
        {"id": "norm", "kind": "node", "title": r"Braces of $\|x\| = \lVert{x}\rVert$", "parent": "roadmap", "result": True,
         "status": "planned"},
    ], []))
    _walk(tmp_path, r"""
      await find('braces');
      assert.deepStrictEqual($$('.pm-hit-title').map(title => title.textContent).sort(),
        ['Braces of {not, and, or}', 'Braces of Γ ∪ {γ}', 'Braces of ‖x‖ = ‖x‖']);
    """, braces)


def test_escaped_titles_read_as_their_pages_show_them_on_cards_and_in_search(tmp_path: Path) -> None:
    """Issue #727: cards and search hits showed `foo\\_bar` where the page's heading reads `foo_bar`. The records come
    from records_from_view, as render builds them, so each changed title reaches the map with its backslashes, backticks
    and dollars escaped, and the map's own reading gives the heading's text back: no code, formula or emphasis appears
    that the heading doesn't show. A title with a formula reaches it as written."""
    titles = {"a": r"Escape foo\_bar", "b": r"Escape \*bold\*", "c": r"Escape \#1", "d": r"Escape a\\b", "e": r"Escape \$a\$",
              "f": r"Escape cost \$5 for $x$", "g": r"Escape \`x\` beside \$y\$ and \*z\*", "h": r"Escape a\\b \* c \$"}
    nodes = (ViewNode("roadmap", "Notes", "scope", (), (("planned", 1),)),
             *(ViewNode(key, title, "node", (), (("planned", 1),), status_key="planned") for key, title in titles.items()))
    metadata = {key: {"parent": "roadmap", "result": True} for key in titles}
    escapes = tmp_path / "escapes"
    project_map.write_project_map(escapes, project_map.build_project_map(*project_map.records_from_view(GraphView("full", "Notes", nodes, ()), metadata)))
    shown = sorted(["Escape foo_bar", "Escape *bold*", "Escape #1", "Escape a\\b", "Escape $a$", "Escape cost $5 for x",
                    "Escape `x` beside $y$ and *z*", "Escape a\\b * c $"])
    _walk(tmp_path, "const shown = " + json.dumps(shown) + ";" + r"""
      assert.deepStrictEqual($$('.pm-result').map(card => card.querySelector('title').textContent).sort(), shown);
      await find('escape');
      assert.deepStrictEqual($$('.pm-hit-title').map(title => title.textContent).sort(), shown);
    """, escapes)


def test_a_part_as_wide_as_the_stage_is_marked_stage_wide(tmp_path: Path) -> None:
    _walk(tmp_path, r"""
      const canvas = $('.pm-stage').querySelector('svg'), stageWidth = $('.pm-stage').getBoundingClientRect().width;
      const spans = node => { const r = node.querySelector('rect'); return +r.getAttribute('x') <= 0 && +r.getAttribute('x') + +r.getAttribute('width') >= stageWidth; };
      const wide = node => node.getAttribute('class').includes('pm-stage-wide');
      assert.strictEqual($$('.pm-part').filter(wide).length, 0, 'the whole project draws no part across the stage');
      for (let i = 0; i < 4; i++) { emit(canvas, 'keydown', {key: '+'}); await wait(10); }
      const parts = $$('.pm-part');
      assert(parts.some(spans), 'zoomed in, a part spans the stage');
      assert.deepStrictEqual(parts.map(wide), parts.map(spans));
    """)


def test_a_parts_share_fully_proved_rounds_as_the_home_page_and_the_book_round_it(tmp_path: Path) -> None:
    """Each region holds DONE fully proved results of TOTAL: none and all, the clamps that keep 0 and 100 for exactly
    none and all, and halves that round to the even neighbour, as render's figure and the book's rows round them (#856)."""
    shares = [(0, 3), (3, 3), (1, 201), (200, 201), (1, 8), (3, 8), (5, 8), (7, 8), (1, 40), (2, 3)]
    records: list[dict[str, object]] = [{"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False}]
    for n, (done, total) in enumerate(shares):
        records.append({"id": f"R{n}", "kind": "scope", "title": f"Case {n}", "parent": "roadmap", "result": False})
        records += [{"id": f"R{n}/r{k}", "kind": "node", "title": f"Result {n}.{k}", "parent": f"R{n}", "result": True,
                     "status": "fully_proved" if k < done else "planned", "fully_proved": k < done} for k in range(total)]
    project_map.write_project_map(tmp_path / "shares", project_map.build_project_map(records, []))
    out = _walk(tmp_path, r"""
      console.log(JSON.stringify($$('.pm-part[data-part^="R"]').map(part => [part.dataset.part, part.getAttribute('aria-label')])));
    """, tmp_path / "shares")
    labels = dict(json.loads(out.splitlines()[0]))
    for n, (done, total) in enumerate(shares):
        assert f", {landing._completion_percentage(done, total)}% fully proved" in labels[f"R{n}"], (done, total, labels[f"R{n}"])


@pytest.mark.parametrize("tracks_lean", [True, False])
def test_a_project_that_tracks_no_lean_shows_no_progress(tmp_path: Path, tracks_lean: bool) -> None:
    # Two results with a kind and one without; the library holds a finished, a ready and a planned result.
    captions = {"Algebra/groups/lagrange": "Theorem", "Algebra/groups/cauchy": "Lemma"}
    _walk(tmp_path, f"const tracked = {str(tracks_lean).lower()};" + r"""
      // Cards are tinted by their status and named with it; or all alike, and named with their kind if they have one.
      const labels = $$('.pm-result').map(node => node.getAttribute('aria-label')).sort();
      assert.deepStrictEqual(labels, tracked
        ? ['Abel summation for ℝ, planned', "Cauchy's theorem, ready to prove", "Lagrange's theorem, fully proved"]
        : ['Abel summation for ℝ', "Cauchy's theorem, Lemma", "Lagrange's theorem, Theorem"]);
      const tinted = $$('.pm-done, .pm-progress, .pm-tile-done, .pm-tile-progress, .pm-mini-done, .pm-mini-progress, .pm-backdrop-done, .pm-backdrop-progress');
      assert.strictEqual(tinted.length > 0, tracked, tinted.map(node => node.getAttribute('class')).join('; '));
      // The outline's finished count, bar and legend, and the reading pane's bar.
      assert.deepStrictEqual($$('.pm-stat').map(stat => stat.querySelector('span').textContent),
        tracked ? ['results', 'sections', 'finished'] : ['results', 'sections']);
      assert.strictEqual($$('.pm-legend').length, tracked ? 1 : 0);
      assert.strictEqual($('.pm-reader').querySelectorAll('.pm-bar').length, tracked ? 1 : 0);
      assert.strictEqual($$('.pm-bar').length, tracked ? 2 : 0);
      // How much of the project is fully proved, as the home page counts it, with the counts on hover, and how much of
      // each part, in its hover text and its name (#856).
      const share = $('.pm-reader').querySelector('.pm-share');
      assert.deepStrictEqual(share && [share.parentNode.textContent, share.title],
        tracked ? ['3 results in 2 sections. 33% fully proved.', '1 of 3 results fully proved'] : null);
      const algebra = $('.pm-part[data-part="Algebra"]');
      assert.strictEqual(algebra.querySelector('title').textContent, tracked ? 'Algebra · 50% fully proved (1 of 2 results)' : 'Algebra');
      assert.strictEqual(algebra.getAttribute('aria-label'), tracked ? 'Algebra, 2 results, 50% fully proved, 1 used elsewhere'
        : 'Algebra, 2 results, 1 used elsewhere');
      // The search box offers Lean names only where the project tracks them, and so does a search that finds nothing.
      const search = $('.pm-search').querySelector('input');
      const offer = tracked ? 'Search theorems by name or Lean name' : 'Search theorems by name';
      assert.deepStrictEqual([search.placeholder, search.getAttribute('aria-label')], [offer, offer]);
      await find('zzz');
      assert.strictEqual($('.pm-hits').textContent, tracked ? 'No theorem or Lean name matches.' : 'No theorem matches.');
      // A selected result's chip says its status; with nothing to say, there is no chip.
      search.value = 'Subgroup.card_dvd'; emit(search, 'input'); await wait(5);
      emit(search, 'keydown', {key: 'Enter'}); await wait(40);
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, "Lagrange's theorem");
      assert.deepStrictEqual($$('.pm-chip', $('.pm-reader')).map(chip => chip.textContent), tracked ? ['fully proved'] : []);
      // The header bands draw bars, and a card's line names an unfinished status; or no bars, and the line names only
      // the result's kind, before its links outside its part.
      assert.strictEqual($$('.pm-seg').length > 0, tracked);
      const lines = $$('.pm-card-meta').map(node => node.textContent);
      assert(lines.length, 'a card line is drawn');
      assert(tracked ? lines.some(line => /ready to prove|planned/.test(line)) : lines.every(line => /^(Theorem|Lemma)( · |$)|^use[ds] /.test(line)),
        lines.join('; '));
      // A finished card's fill says so, and its line names no status.
      const finished = $$('.pm-card-meta').find(node => node.dataset.key === 'cm:Algebra/groups/lagrange');
      assert(finished, lines.join('; '));
      assert(finished.textContent.startsWith(tracked ? 'used ' : 'Theorem · used '), finished.textContent);
      if (!tracked) {
        // No status words in the map's labels.
        const said = $$('text').map(node => node.textContent).filter(text => /fully proved|ready to prove|planned|finished/.test(text));
        assert.deepStrictEqual(said, []);
      }
      // Lagrange's local graph names its cards as the map does.
      const rect = $('.pm-result[data-result="Algebra/groups/lagrange"]').querySelector('rect');
      await press(rect);
      assert(!$('.pm-local').hidden);
      assert.deepStrictEqual($$('.pm-result').map(node => node.getAttribute('aria-label')).sort(), labels);
    """, _library(tmp_path, captions=captions, tracks_lean=tracks_lean))


def test_search_finds_results_in_a_flat_roadmap(tmp_path: Path) -> None:
    # Results straight under the root live in a generated part whose id they don't extend.
    flat = tmp_path / "flat"
    project_map.write_project_map(flat, project_map.build_project_map([
        {"id": "roadmap", "kind": "scope", "title": "Notes", "parent": None, "result": False},
        {"id": "flat", "kind": "node", "title": "Flat result", "parent": "roadmap", "result": True, "status": "planned"},
        {"id": "other", "kind": "node", "title": "Other result", "parent": "roadmap", "result": True, "status": "planned"},
    ], [("other", "flat", 1, 0)]))
    _walk(tmp_path, r"""
      const search = await find('flat');
      assert.strictEqual($$('.pm-hit').length, 1);
      emit(search, 'keydown', {key: 'Enter'}); await wait(40);
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Flat result');
      assert.strictEqual(location.hash, '#result=flat');
    """, flat)


def test_lists_page_through_every_entry_and_back_restores_the_search_and_scroll(tmp_path: Path) -> None:
    hub = tmp_path / "hub"
    records: list[dict[str, object]] = [
        {"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False},
        {"id": "c", "kind": "scope", "title": "Chapter", "parent": "roadmap", "result": False},
        {"id": "c/hub", "kind": "node", "title": "Hub lemma", "parent": "c", "result": True, "status": "fully_proved"},
    ]
    records += [{"id": f"c/u{index:02d}", "kind": "node", "title": f"User {index:02d}", "parent": "c", "result": True,
                 "status": "planned"} for index in range(20)]
    project_map.write_project_map(hub, project_map.build_project_map(records, [(f"c/u{index:02d}", "c/hub", 1, 0) for index in range(20)]))
    _walk(tmp_path, r"""
      const search = $('.pm-search').querySelector('input'), reader = $('.pm-reader');
      await open('hub');
      assert.strictEqual(reader.querySelector('h2').textContent, 'Hub lemma');
      assert.strictEqual(search.value, 'hub', 'the box keeps the query as typed');
      // Twenty results use it: the first twelve show, and the rest are one button away.
      const usedBy = () => $$('.pm-paged', reader).at(-1);
      assert.strictEqual(usedBy().querySelectorAll('li').length, 12);
      emit(usedBy().querySelector('.pm-show-more'), 'click');
      assert.strictEqual(usedBy().querySelectorAll('li').length, 20);
      assert(usedBy().querySelector('.pm-show-more').hidden, 'nothing is left to show');
      // Following one and coming Back restores the search box, the reading pane's scroll and the announcement.
      reader.scrollTop = 140;
      emit($$('button', usedBy()).find(b => b.textContent.includes('User 15')), 'click'); await wait(40);
      assert.strictEqual(reader.querySelector('h2').textContent, 'User 15');
      assert.strictEqual(reader.scrollTop, 0, 'a new result opens at its top');
      search.value = 'something else';
      history.back(); await wait(40);
      assert.strictEqual(reader.querySelector('h2').textContent, 'Hub lemma');
      assert.strictEqual(search.value, 'hub');
      assert.strictEqual(reader.scrollTop, 140);
      assert.strictEqual($('.pm-sr').textContent, 'Showing Hub lemma');
      emit($$('button').find(b => b.textContent === 'Whole project'), 'click'); await wait(30);
      assert.strictEqual($('.pm-sr').textContent, 'Whole project');
    """, hub)


def test_one_click_picks_a_part_in_place_and_its_neighbours_are_a_row_away(tmp_path: Path) -> None:
    _walk(tmp_path, r"""
      await wait(20);
      const tile = id => $$('.pm-part').find(node => node.getAttribute('data-part') === id);
      const tap = async id => {
        const rect = tile(id).querySelector('rect');
        emit(rect, 'pointerdown', {button: 0, clientX: 30, clientY: 30, pointerId: 1});
        emit(rect, 'pointerup', {button: 0, clientX: 30, clientY: 30, pointerId: 1});
        await wait(40);
      };
      const names = role => $$('button', $('.pm-reader').querySelector('.pm-' + role))
        .map(button => button.querySelector('.pm-link-name').querySelector('span').textContent);
      // One click picks Analysis where it is: the pane names what it builds on, outlined, with an arrow from it.
      await tap('Analysis');
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Analysis');
      assert.strictEqual(location.hash, '', 'picking is not navigation');
      assert.deepStrictEqual(names('uses'), ['Algebra']);
      assert(tile('Algebra').getAttribute('class').includes('pm-uses') && tile('Analysis').getAttribute('class').includes('pm-picked'));
      assert.strictEqual($$('.pm-link').filter(path => !path.getAttribute('class').includes('pm-flowing')).length, 1);
      // Dots flow along it from Algebra, which is used, into Analysis.
      const flows = $$('.pm-flowing'), start = flows[0].getAttribute('d').match(/^M([-\d.]+),([-\d.]+)/).slice(1).map(Number);
      const gap = id => { const r = tile(id).querySelector('rect'), x = +r.getAttribute('x'), y = +r.getAttribute('y');
        return Math.hypot(Math.max(x - start[0], 0, start[0] - x - r.getAttribute('width')), Math.max(y - start[1], 0, start[1] - y - r.getAttribute('height'))); };
      assert.strictEqual(flows.length, 1);
      assert(gap('Algebra') < gap('Analysis'), 'the flow starts at Algebra');
      // Its row picks Algebra where it sits, used by Analysis.
      emit($('.pm-reader').querySelector('.pm-uses').querySelector('button'), 'click'); await wait(60);
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Algebra');
      assert.deepStrictEqual(names('used-by'), ['Analysis']);
      // A second click on the picked part goes inside and keeps its arrow out to Analysis, starting on the stage.
      await tap('Algebra');
      assert.strictEqual(location.hash, '#part=Algebra');
      const kept = $$('.pm-link').filter(path => !path.getAttribute('class').includes('pm-flowing'));
      assert.deepStrictEqual(kept.map(path => path.dataset.key), ['link:used-by:Analysis']);
      const [x, y] = kept[0].getAttribute('d').match(/^M([-\d.]+),([-\d.]+)/).slice(1).map(Number);
      assert(x >= 0 && x <= 1200 && y >= 0 && y <= 800, 'the arrow starts on the stage, at ' + [x, y]);
      // Escape clears it.
      emit(document, 'keydown', {key: 'Escape'}); await wait(40);
      assert.strictEqual($$('.pm-link').length, 0);
    """)


# A picked part's arrows as drawn: `arrows(home)` reads each from its key, with `home` the tile the picked part shows as,
# and an arrow runs from what is used to what uses it. With the geometry the arrow tests below check them by.
_PICKED_ARROWS = r"""
const tile = id => $$('.pm-part').find(node => node.getAttribute('data-part') === id);
const box = id => { const r = tile(id).querySelector('rect');
  return {x: +r.getAttribute('x'), y: +r.getAttribute('y'), w: +r.getAttribute('width'), h: +r.getAttribute('height'), rx: +r.getAttribute('rx')}; };
const tap = async id => {
  const rect = tile(id).querySelector('rect');
  emit(rect, 'pointerdown', {button: 0, clientX: 30, clientY: 30, pointerId: 1});
  emit(rect, 'pointerup', {button: 0, clientX: 30, clientY: 30, pointerId: 1});
  await wait(60);
};
// How far a point lies off a box's outline, inside it or out; how far along its edge from the nearer corner; whether it
// lies inside the outline drawPart rounds; and the gap between two boxes.
const off = (b, [x, y]) => {
  const dx = Math.max(b.x - x, 0, x - b.x - b.w), dy = Math.max(b.y - y, 0, y - b.y - b.h);
  return dx || dy ? Math.hypot(dx, dy) : Math.min(x - b.x, b.x + b.w - x, y - b.y, b.y + b.h - y);
};
const upright = (b, [x]) => Math.abs(x - b.x) <= 0.1 || Math.abs(x - b.x - b.w) <= 0.1;
const fromCorner = (b, [x, y]) => upright(b, [x, y]) ? Math.min(y - b.y, b.y + b.h - y) : Math.min(x - b.x, b.x + b.w - x);
const inside = (b, [x, y]) => x > b.x && x < b.x + b.w && y > b.y && y < b.y + b.h && Math.hypot(
  x - Math.min(Math.max(x, b.x + b.rx), b.x + b.w - b.rx), y - Math.min(Math.max(y, b.y + b.rx), b.y + b.h - b.rx)) < b.rx;
const gap = (a, b) => Math.hypot(Math.max(a.x - b.x - b.w, 0, b.x - a.x - a.w), Math.max(a.y - b.y - b.h, 0, b.y - a.y - a.h));
const length = (p, q) => Math.hypot(q[0] - p[0], q[1] - p[1]);
const turn = (a, b, c) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
const arrows = home => $$('.pm-link').filter(path => !path.getAttribute('class').includes('pm-flowing')).map(path => {
  const [, role, other] = path.dataset.key.split(':'), n = path.getAttribute('d').match(/-?[\d.]+/g).map(Number);
  return {key: path.dataset.key, d: path.getAttribute('d'), title: path.querySelector('title').textContent,
    from: role === 'uses' ? other : home, to: role === 'uses' ? home : other, start: n.slice(0, 2), control: n.slice(2, 4), end: n.slice(4, 6)};
});
// Each end lies on the edge of a tile the map draws, clear of its rounded corners.
const onEdges = list => list.forEach(a => {
  for (const [id, point, end] of [[a.from, a.start, 'starts'], [a.to, a.end, 'ends']]) {
    assert(tile(id), a.key + ' ' + end + ' on ' + id + ', which the map does not draw');
    assert(off(box(id), point) <= 0.1, a.key + ' ' + end + ' ' + off(box(id), point) + ' off the edge of ' + id);
    assert(fromCorner(box(id), point) >= box(id).rx - 0.1, a.key + ' ' + end + ' where a corner of ' + id + ' rounds: ' + a.d);
  }
});
// An arrow between neighbours runs along the gap between them: out of every part but those around both, it bends
// halfway across the gap and arrives square to the edge it ends on, so its head points in.
const alongGap = a => {
  assert(gap(box(a.from), box(a.to)) <= 16.5 * Math.SQRT2, a.key + ' joins neighbours, not parts ' + gap(box(a.from), box(a.to)) + ' apart');
  const parts = $$('.pm-part').map(node => node.getAttribute('data-part'))
    .filter(id => !a.from.startsWith(id + '/') && !a.to.startsWith(id + '/'));
  for (let t = 0.05; t < 1; t += 0.05) {
    const at = [0, 1].map(k => (1 - t) * (1 - t) * a.start[k] + 2 * (1 - t) * t * a.control[k] + t * t * a.end[k]);
    const into = parts.find(id => inside(box(id), at));
    assert(!into, a.key + ' runs into ' + into + ' at ' + at + ': ' + a.d);
  }
  const along = upright(box(a.to), a.end) ? 1 : 0, across = 1 - along;
  assert(Math.abs(a.control[along] - a.end[along]) <= 0.1, a.key + ' lands square: ' + a.d);
  assert(Math.abs(2 * Math.abs(a.control[across] - a.end[across]) - Math.abs(a.start[across] - a.end[across])) <= 0.3,
    a.key + ' bends halfway across the gap: ' + a.d);
  assert(!inside(box(a.from), a.control) && !inside(box(a.to), a.control), a.key + ' bends inside the gap: ' + a.d);
};
// A lone arrow along a gap centres on the stretch where the two edges face each other, clear of their rounded corners,
// or on the gaps' crossing when they do not, and runs 4 + 0.6 x (60 - the gap) px along it.
const lone = a => {
  const A = box(a.from), B = box(a.to), j = upright(B, a.end) ? 1 : 0, across = Math.abs(a.end[1 - j] - a.start[1 - j]);
  const lo = b => (j ? b.y : b.x) + b.rx, hi = b => (j ? b.y + b.h : b.x + b.w) - b.rx;
  const middle = (Math.max(lo(A), lo(B)) + Math.min(hi(A), hi(B))) / 2;
  assert(Math.abs((a.start[j] + a.end[j]) / 2 - middle) <= 0.5, a.key + ' centres on ' + middle + ': ' + a.d);
  assert(Math.abs(Math.abs(a.end[j] - a.start[j]) - (4 + 0.6 * (60 - across))) <= 0.5, a.key + ' runs its length along the gap: ' + a.d);
};
// Where the two boxes face each other along their edges' straight parts, neither end lies across the gap from a third
// part: one whose extent along the edge holds the end and that reaches within the gap's width of it.
const clearAcross = a => {
  const A = box(a.from), B = box(a.to), j = upright(B, a.end) ? 1 : 0, k = 1 - j, g = Math.abs(a.end[k] - a.start[k]);
  const lo = b => (j ? b.y : b.x) + b.rx, hi = b => (j ? b.y + b.h : b.x + b.w) - b.rx;
  if (Math.min(hi(A), hi(B)) < Math.max(lo(A), lo(B))) return;
  const parts = $$('.pm-part').map(node => node.getAttribute('data-part'))
    .filter(id => id !== a.from && id !== a.to && !a.from.startsWith(id + '/') && !a.to.startsWith(id + '/'));
  for (const [point, toward, end] of [[a.start, a.end, 'starts'], [a.end, a.start, 'ends']]) {
    const reach = [point[k], point[k] + Math.sign(toward[k] - point[k]) * (g + 0.5)].sort((x, y) => x - y);
    const third = parts.find(id => {
      const o = box(id), p0 = j ? o.y : o.x, p1 = p0 + (j ? o.h : o.w), o0 = k ? o.y : o.x, o1 = o0 + (k ? o.h : o.w);
      return point[j] > p0 + 0.5 && point[j] < p1 - 0.5 && o1 >= reach[0] && o0 <= reach[1];
    });
    assert(!third, a.key + ' ' + end + ' across the gap from ' + third + ': ' + a.d);
  }
};
// A pair linked both ways along a gap keeps its ends 8 px apart, to within the paths' rounding, and the two do not
// cross.
const apart = (there, back) => {
  assert(length(there.start, back.end) >= 7.85 && length(there.end, back.start) >= 7.85, there.d + ' and ' + back.d + ' meet');
  assert(turn(there.start, there.end, back.start) * turn(there.start, there.end, back.end) > 0 ||
    turn(back.start, back.end, there.start) * turn(back.start, back.end, there.end) > 0, there.d + ' crosses ' + back.d);
};
"""


@pytest.mark.parametrize(("sizes", "back", "zoom_outs", "neighbours"), [
    # Uneven chapters pack in offset rows: c2 and c4 lean over c0's top edge, and c1 sits square beside it.
    ((3, 6, 1, 4, 2, 5), (1, 3), 0, ("used-by:c1", "uses:c1", "uses:c2", "uses:c4")),
    # Small chapters share a short row. Zoomed out as far as the map goes, the arrows between c0 and c1 reach the ends
    # of their edges, and c5, meeting c0 only at a corner, runs through the gaps' crossing.
    ((2, 2, 40, 2, 40, 40), (1,), 6, ("used-by:c1", "uses:c1", "uses:c4", "uses:c5")),
    # Every link runs both ways: c1 sits beside c0, and c2 and c3 below it.
    ((3, 6, 1, 4, 2, 5), (1, 2, 3, 4, 5), 0, ("used-by:c1", "uses:c1", "used-by:c2", "uses:c2", "used-by:c3", "uses:c3")),
    # Every link runs both ways, zoomed out once: c1 sits beside c0 and c3 below it, and c4 meets c0 only at a corner,
    # with c1 in the wider gap between them, so its pair crosses the other gap, its ends just 8 px apart.
    ((6, 2, 38, 16, 34, 28), (1, 2, 3, 4, 5), 1,
     ("used-by:c1", "uses:c1", "used-by:c3", "uses:c3", "used-by:c4", "uses:c4")),
], ids=["offset-rows", "short-row-zoomed-out", "both-ways", "corner-pair-zoomed-out"])
def test_a_picked_parts_arrows_start_and_end_on_edges_even_between_neighbours(
    tmp_path: Path, sizes: tuple[int, ...], back: tuple[int, ...], zoom_outs: int, neighbours: tuple[str, ...],
) -> None:
    """Chapter c0 uses the others, and some use it back. Picked, it has neighbours a gap apart and chapters further off.
    Every arrow starts and ends on parts' edges, clear of their rounded corners, and is long enough to read. Between
    neighbours an arrow runs along the gap, and a pair linked both ways keeps its ends apart and does not cross; a pair
    further off shares its ends and bows apart."""
    chapters = tmp_path / "chapters"
    records: list[dict[str, object]] = [{"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False}]
    for chapter, size in enumerate(sizes):
        records.append({"id": f"c{chapter}", "kind": "scope", "title": f"Chapter {chapter}", "parent": "roadmap", "result": False})
        records += [{"id": f"c{chapter}/r{index}", "kind": "node", "title": f"Result {chapter}.{index}", "parent": f"c{chapter}",
                     "result": True, "status": "planned"} for index in range(size)]
    relations = [("c0/r0", f"c{chapter}/r0", 1, 0) for chapter in range(1, len(sizes))]
    relations += [(f"c{chapter}/r{min(1, sizes[chapter] - 1)}", "c0/r1", 1, 0) for chapter in back]
    project_map.write_project_map(chapters, project_map.build_project_map(records, relations))
    keys = sorted([f"link:uses:c{chapter}" for chapter in range(1, len(sizes))] + [f"link:used-by:c{chapter}" for chapter in back])
    setup = {"KEYS": keys, "NEIGHBOURS": sorted(neighbours), "OUTS": zoom_outs}
    _walk(tmp_path, _PICKED_ARROWS + "".join(f"const {name} = {json.dumps(value)};\n" for name, value in setup.items()) + r"""
      await wait(20);
      await tap('c0');
      const zoomOut = $$('button').find(button => button.getAttribute('aria-label') === 'Zoom out');
      for (let step = 0; step < OUTS; step++) { emit(zoomOut, 'click'); await wait(10); }
      assert(tile('c0').getAttribute('class').includes('pm-picked'), 'c0 stays picked');
      const drawn = arrows('c0'), arrow = key => drawn.find(a => a.key === 'link:' + key);
      assert.deepStrictEqual(drawn.map(a => a.key).sort(), KEYS);
      onEdges(drawn);
      for (const a of drawn) {
        assert(length(a.start, a.end) >= 24, a.key + ' is ' + length(a.start, a.end) + ' long');
        assert.strictEqual($('[data-key="flow:' + a.key.slice(5) + '"]').getAttribute('d'), a.d, 'the dots flow along ' + a.key);
      }
      assert(drawn.some(a => gap(box(a.from), box(a.to)) >= 60), 'some chapter is further off');
      NEIGHBOURS.map(arrow).forEach(alongGap);
      NEIGHBOURS.map(arrow).forEach(clearAcross);
      const reverse = key => (key.startsWith('uses:') ? 'used-by:' : 'uses:') + key.split(':')[1];
      NEIGHBOURS.filter(key => !arrow(reverse(key))).map(arrow).forEach(lone);
      // Neighbours that meet only at a corner: the arrow crosses the wider gap, the one across x on a tie, unless a
      // third part lies in that gap between them.
      const meets = (o, r) => Math.min(o.x + o.w, r.x + r.w) > Math.max(o.x, r.x) && Math.min(o.y + o.h, r.y + r.h) > Math.max(o.y, r.y);
      for (const a of NEIGHBOURS.map(arrow)) {
        const A = box(a.from), B = box(a.to);
        const gx = Math.max(A.x - B.x - B.w, B.x - A.x - A.w), gy = Math.max(A.y - B.y - B.h, B.y - A.y - A.h);
        if (!(gx > 0 && gy > 0)) continue;
        const wider = gx >= gy - 1e-3, x0 = Math.min(A.x, B.x), y0 = Math.min(A.y, B.y);
        const x1 = Math.max(A.x + A.w, B.x + B.w), y1 = Math.max(A.y + A.h, B.y + B.h);
        const strip = wider ? {x: Math.min(A.x + A.w, B.x + B.w), y: y0, w: gx, h: y1 - y0}
          : {x: x0, y: Math.min(A.y + A.h, B.y + B.h), w: x1 - x0, h: gy};
        const third = $$('.pm-part').map(node => node.getAttribute('data-part'))
          .find(id => id !== a.from && id !== a.to && meets(box(id), strip));
        assert.strictEqual(upright(B, a.end), wider !== !!third, a.key + ' crosses the wider gap unless ' + third + ' lies in it: ' + a.d);
      }
      // A pair linked both ways keeps its arrows apart: along a gap their ends lie apart and they do not cross; further
      // apart they share their ends and bow to either side.
      for (const key of drawn.map(a => a.key.slice(5)).filter(key => key.startsWith('uses:') && arrow('used-by:' + key.slice(5)))) {
        const there = arrow(key), back = arrow('used-by:' + key.slice(5));
        if (NEIGHBOURS.includes(key)) apart(there, back);
        else {
          assert(length(there.start, back.end) <= 0.1 && length(there.end, back.start) <= 0.1, there.d + ' and ' + back.d + ' share their ends');
          assert(turn(there.start, there.end, there.control) * turn(there.start, there.end, back.control) < 0, there.d + ' and ' + back.d + ' bow apart');
        }
      }
    """, chapters)


def _sectioned(sections: tuple[tuple[int | tuple[int, ...], ...], ...]) -> list[dict[str, object]]:
    """Records for chapters of sections of the given sizes, a tuple standing for a section of sub-sections of those
    sizes: Chapter c (id ``c{c}``), Section c.s (``c{c}/s{s}``), Section c.s.t (``c{c}/s{s}/s{t}``), and results
    ``r0``, ``r1``, ... in each section or sub-section."""
    records: list[dict[str, object]] = [{"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False}]

    def scope(pid: str, title: str, parent: str, results: int) -> None:
        records.append({"id": pid, "kind": "scope", "title": title, "parent": parent, "result": False})
        records.extend({"id": f"{pid}/r{index}", "kind": "node", "title": f"{title}, result {index}", "parent": pid,
                        "result": True, "status": "planned"} for index in range(results))

    for chapter, sizes in enumerate(sections):
        scope(f"c{chapter}", f"Chapter {chapter}", "roadmap", 0)
        for section, size in enumerate(sizes):
            scope(f"c{chapter}/s{section}", f"Section {chapter}.{section}", f"c{chapter}", size if isinstance(size, int) else 0)
            for sub, count in enumerate(() if isinstance(size, int) else size):
                scope(f"c{chapter}/s{section}/s{sub}", f"Section {chapter}.{section}.{sub}", f"c{chapter}/s{section}", count)
    return records


@pytest.mark.parametrize(("sections", "picked", "other", "both", "clear"), [
    # Section 0.0 sits over the right end of the wider Section 0.2; the line between their middles leaves it through
    # its left edge.
    (((4, 9, 6), (43, 58), (52, 37, 7, 12, 19, 2, 6, 37, 1), (49, 2, 2, 30)), "c0/s0", "c0/s2", True, True),
    # Section 0.1 ends a row over Section 0.2, which spans the chapter, and Section 0.6 lies beside the gap between them.
    (((29, 1, 57, 5, 11, 9, 25), (1, 1, 7)), "c0/s1", "c0/s2", True, True),
    # Narrow Section 4.3 sits over the right end of Section 4.4: each head goes toward the other's middle, where its
    # edge has room.
    (((32, 41), (1, 55, 44, 12, 1, 14), (60, 39, 3, 33, 1), (37, 1, 17, 3, 39), (3, 11, 8, 1, 29, 35),
      (23, 27, 29, 2, 14, 37, 18, 21, 5), (3, 2, 1)), "c4/s3", "c4/s4", True, True),
    # Short Section 2.4 sits beside the foot of tall Section 2.8, between sections level with it. Kept off the stretches
    # those face, the pair's arrows would be under 24 px, so they run past them, splitting where both heads have room.
    (((30, 8, 13, 9, 3, 34, 25), (1, 54, 1, 37, 37, 43, 13), (42, 15, 7, 30, 1, 15, 15, 15, 54)), "c2/s4", "c2/s8", True,
     False),
    # Section 0.4 meets Section 0.2 only at a corner, and Section 0.5 lies in the gap whose sides come closer: the lone
    # arrow takes the other gap.
    (((21, 4, 2, 5, 26, 3, 35, 9), (8, 4, 2, 40, 3, 21, 17), (1, 1, 19), (2, 21, 11, 1, 51)), "c0/s4", "c0/s2", False, True),
    # Section 0.0.0, inside the open Section 0.0, sits over Section 0.1, past its parent's edge, and Section 0.2 reaches
    # into the gap beside it: the pair keeps to where the two face each other.
    ((((26, 6, 10), 47, 11), (50, 56), (6, 5), ((30, 30), 45, 14)), "c0/s0/s0", "c0/s1", True, True),
], ids=["over-an-end", "over-a-wide-row", "over-a-short-end", "beside-a-tall-one", "corner-past-a-third", "past-its-parent"])
def test_a_picked_sections_arrows_to_a_neighbour_run_along_the_gap(
    tmp_path: Path, sections: tuple[tuple[int | tuple[int, ...], ...], ...], picked: str, other: str, both: bool, clear: bool,
) -> None:
    """Each chapter holds sections of the given sizes, a tuple standing for a section of sub-sections, and at the opening
    pose the picked part's chapter and section are open. The picked part uses a neighbour, which uses it back when
    ``both``. Picked, its arrows to that neighbour run along the gap between them, at least 24 px long, and on the
    edges that face each other when the two do; when ``clear``, off any stretch a third part faces across the gap. A
    lone arrow centres on the stretch where those edges face each other, or on the gaps' crossing; a pair keeps its
    ends apart and does not cross."""
    path = tmp_path / "sections"
    relations = [(f"{picked}/r0", f"{other}/r0", 1, 0)] + ([(f"{other}/r1", f"{picked}/r0", 1, 0)] if both else [])
    project_map.write_project_map(path, project_map.build_project_map(_sectioned(sections), relations))
    setup = {"PICKED": picked, "OTHER": other, "BOTH": both, "CLEAR": clear}
    _walk(tmp_path, _PICKED_ARROWS + "".join(f"const {name} = {json.dumps(value)};\n" for name, value in setup.items()) + r"""
      await wait(30);
      assert(tile(PICKED) && tile(OTHER), 'the chapter is open');
      await tap(PICKED);
      const drawn = arrows(PICKED), arrow = role => drawn.find(a => a.key === 'link:' + role + ':' + OTHER);
      assert.deepStrictEqual(drawn.map(a => a.key).sort(), (BOTH ? ['link:used-by:' + OTHER] : []).concat(['link:uses:' + OTHER]));
      onEdges(drawn);
      for (const a of drawn) {
        assert(length(a.start, a.end) >= 24, a.key + ' is ' + length(a.start, a.end) + ' long');
        alongGap(a);
        if (CLEAR) clearAcross(a);
        // Boxes that overlap along one axis face each other across the other, and the ends lie on the facing edges.
        const A = box(a.from), B = box(a.to), lo = (b, k) => k ? b.y : b.x, hi = (b, k) => k ? b.y + b.h : b.x + b.w;
        for (const k of [0, 1].filter(k => Math.min(hi(A, k), hi(B, k)) > Math.max(lo(A, k), lo(B, k)))) {
          const j = 1 - k, [from, to] = hi(A, j) <= lo(B, j) ? [hi(A, j), lo(B, j)] : [lo(A, j), hi(B, j)];
          assert(Math.abs(a.start[j] - from) <= 0.1 && Math.abs(a.end[j] - to) <= 0.1, a.key + ' joins the facing edges: ' + a.d);
        }
      }
      if (BOTH) apart(arrow('uses'), arrow('used-by'));
      else lone(arrow('uses'));
    """, path)


def test_a_chapters_linked_sections_show_their_heaviest_links_at_rest(tmp_path: Path) -> None:
    """Sections 0.1 to 0.4 use Section 0.0, and Section 0.3 also uses Section 0.1, which uses Section 0.0: the chapter
    lays its sections out in layers and draws, at rest, the links the layout keeps, leaving out 0.0 to 0.3, which the
    chain through 0.1 implies (#906). The chapter opened by a second click keeps them as they are. A picked section's
    own arrows replace its links there, and the others go faint; a result the reader arrives at shows its own links, so
    none show there."""
    path = tmp_path / "layers"
    relations = [(f"c0/s{k}/r0", "c0/s0/r0", 1, 0) for k in range(1, 5)] + [("c0/s3/r1", "c0/s1/r1", 1, 0)]
    project_map.write_project_map(path, project_map.build_project_map(_sectioned(((3, 3, 3, 3, 3),)), relations))
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(30);
      // A faint link is drawn pale, with a pale head, so a trunk's paths, which share pixels, never add up darker.
      const routes = () => $$('path[data-key^="proute:"]').filter(path => !path.closest('.pm-ghost')).map(path => {
        const faint = path.getAttribute('class').includes('pm-dimmed');
        assert.strictEqual(path.getAttribute('marker-end'), faint ? 'url(#pm-arrow-faint)' : 'url(#pm-arrow)');
        return path.dataset.key + (faint ? ' faint' : '');
      }).sort();
      assert(tile('c0/s0') && tile('c0/s4'), 'the chapter is open');
      assert($('.pm-edge-key').textContent.includes('the parts a part uses most, to it'));
      assert.deepStrictEqual(routes(), ['proute:c0/s0>c0/s1', 'proute:c0/s0>c0/s2', 'proute:c0/s0>c0/s4', 'proute:c0/s1>c0/s3']);
      // What a section uses sits in a row above it.
      assert(box('c0/s0').y + box('c0/s0').h < box('c0/s1').y && box('c0/s1').y + box('c0/s1').h < box('c0/s3').y);
      const title = $('path[data-key="proute:c0/s1>c0/s3"] title').textContent;
      assert.strictEqual(title, 'Section 0.3 uses Section 0.1: 1 link');
      await tap('c0'); await tap('c0');
      assert.strictEqual(location.hash, '#part=c0');
      assert.deepStrictEqual(routes(), ['proute:c0/s0>c0/s1', 'proute:c0/s0>c0/s2', 'proute:c0/s0>c0/s4', 'proute:c0/s1>c0/s3']);
      await tap('c0/s1');
      assert.deepStrictEqual(routes(), ['proute:c0/s0>c0/s2 faint', 'proute:c0/s0>c0/s4 faint']);
      await open('Section 0.3, result 0');
      assert.deepStrictEqual(routes(), []);
    """, path)


def test_a_picked_part_keeps_the_links_at_rest_its_arrows_leave_out(tmp_path: Path) -> None:
    """Sections 0.1 to 0.10 each use Section 0.0. Picked, Section 0.0 draws arrows to the 8 its reading pane lists, and
    its links at rest to those go; its links to the other two stay, as they were, since no arrow replaces them."""
    path = tmp_path / "hub"
    relations = [(f"c0/s{k}/r0", "c0/s0/r0", 1, 0) for k in range(1, 11)]
    project_map.write_project_map(path, project_map.build_project_map(_sectioned(((3,) * 11,)), relations))
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(30);
      const routes = () => $$('path[data-key^="proute:"]').filter(path => !path.closest('.pm-ghost'));
      const users = Array.from({length: 10}, (_, k) => 'c0/s' + (k + 1));
      assert.deepStrictEqual(routes().map(path => path.dataset.key).sort(), users.map(id => 'proute:c0/s0>' + id).sort());
      await tap('c0/s0');
      const drawn = arrows('c0/s0').map(a => a.to), kept = routes().map(path => path.dataset.key.split('>')[1]);
      assert.strictEqual(drawn.length, 8, drawn.join());
      assert.deepStrictEqual(drawn.concat(kept).sort(), users.slice().sort());
      for (const path of routes()) {
        assert(!path.getAttribute('class').includes('pm-dimmed') && path.getAttribute('marker-end') === 'url(#pm-arrow)', path.dataset.key);
      }
    """, path)


def test_a_parts_links_at_rest_wait_for_the_zoom_where_their_strokes_keep_apart(tmp_path: Path) -> None:
    """Sections 0.2 and 0.3 each use Sections 0.0 and 0.1, so in Chapter 0's layers two of its links cross between the
    rows, side by side a lane apart at the chapter's fit. Strokes keep their widths in pixels as the camera pulls back,
    so at the opening pose, where the chapter shows its sections at a fraction of its fit, the links wait; the chapter
    opened by a second click shows them, and pulled back a tenth at a time, no two that show come within a pixel of each
    other side by side, or within a lane end to end, until they go."""
    path = tmp_path / "crossing"
    relations = [("c0/s2/r0", "c0/s0/r0", 1, 0), ("c0/s2/r1", "c0/s1/r0", 1, 0), ("c0/s3/r0", "c0/s0/r1", 1, 0),
                 ("c0/s3/r1", "c0/s1/r1", 1, 0)]
    project_map.write_project_map(path, project_map.build_project_map(_sectioned(((3, 3, 3, 3), (3, 3, 3), (3, 3, 3))), relations))
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(30);
      const canvas = $('.pm-stage').querySelector('svg');
      const drawn = () => $$('path[data-key^="proute:"]').filter(path => !path.closest('.pm-ghost'));
      // A route's corners on the screen, read from its path: its start, each rounded corner's point, and its end.
      const corners = path => {
        const t = path.getAttribute('d').match(/[MLQ]|-?[\d.]+/g), out = [];
        for (let i = 0; i < t.length;) {
          const command = t[i++];
          if (command === 'Q') { out.push([+t[i], +t[i + 1]]); i += 4; continue; }
          const point = [+t[i], +t[i + 1]];
          i += 2;
          if (t[i] !== 'Q') out.push(point);
        }
        return out;
      };
      const legsOf = points => points.slice(1).map((q, k) => {
        const p = points[k];
        return Math.abs(q[0] - p[0]) <= Math.abs(q[1] - p[1]) ? {axis: 'x', at: p[0], lo: Math.min(p[1], q[1]), hi: Math.max(p[1], q[1])}
          : {axis: 'y', at: p[1], lo: Math.min(p[0], q[0]), hi: Math.max(p[0], q[0])};
      });
      // On the screen, give or take the paths' rounding to a tenth of a pixel; returns how many links show.
      const keptApart = () => {
        const routes = drawn().map(path => ({key: path.dataset.key, ends: path.dataset.key.slice(7).split('>'),
          width: +path.getAttribute('stroke-width'), legs: legsOf(corners(path))}));
        routes.forEach((p, i) => routes.slice(i + 1).forEach(q => {
          if (p.ends.some(id => q.ends.includes(id))) return;
          for (const a of p.legs) for (const b of q.legs) {
            if (a.axis !== b.axis) continue;
            const gap = Math.abs(a.at - b.at) - (p.width + q.width) / 2, ends = Math.max(a.lo, b.lo) - Math.min(a.hi, b.hi);
            assert(gap >= 0.85 || ends >= 4.85, p.key + ' and ' + q.key + ' run together: ' + gap.toFixed(2) + ' px apart, ends ' + ends.toFixed(2) + ' px apart');
          }
        }));
        return routes.length;
      };
      assert(tile('c0/s0') && tile('c0/s3'), 'the chapter shows its sections at the opening pose');
      assert.strictEqual(keptApart(), 0, 'its links wait');
      await tap('c0'); await tap('c0');
      assert.strictEqual(keptApart(), 4);
      for (const path of drawn()) assert.strictEqual(path.getAttribute('stroke-width'), '3.00', path.dataset.key);
      let steps = 0;
      while (drawn().length) {
        assert(++steps < 20, 'the links go as the camera pulls back');
        const c0 = box('c0');
        emit(canvas, 'wheel', {deltaX: 0, deltaY: -Math.log(0.9) / 0.008, ctrlKey: true, clientX: c0.x + c0.w / 2, clientY: c0.y + c0.h / 2});
        await wait(20);
        keptApart();
      }
      assert(steps > 1 && tile('c0/s0'), 'the sections still show where the links go');
    """, path)


def _hidden_sections(path: Path, sections: int, extra: int = 0) -> Path:
    """Chapters 0 and 2 of two heavy sections each, and Chapter 1 of ``sections`` light ones. Section 0.0 uses Sections
    1.1, 1.2 and 0.1 and Section 2.1; Sections 1.3 and 2.0 use Sections 0.0 and 1.1; Section 1.1 uses Section 1.4.
    Section 0.0 also uses the ``extra`` sections of Chapter 1 from Section 1.5 on."""
    records: list[dict[str, object]] = [{"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False}]
    for chapter, count in enumerate((2, sections, 2)):
        records.append({"id": f"c{chapter}", "kind": "scope", "title": f"Chapter {chapter}", "parent": "roadmap", "result": False})
        for section in range(count):
            records.append({"id": f"c{chapter}/s{section}", "kind": "scope", "title": f"Section {chapter}.{section}",
                            "parent": f"c{chapter}", "result": False})
            size = 50 if chapter != 1 else 3 if section == 1 else 1
            records += [{"id": f"c{chapter}/s{section}/r{index}", "kind": "node", "title": f"Result {chapter}.{section}.{index}",
                         "parent": f"c{chapter}/s{section}", "result": True, "status": "planned"} for index in range(size)]
    relations = [("c0/s0/r0", "c1/s1/r0", 1, 0), ("c0/s0/r1", "c1/s2/r0", 1, 0), ("c0/s0/r2", "c0/s1/r0", 1, 0),
                 ("c1/s3/r0", "c0/s0/r3", 1, 0), ("c1/s1/r1", "c1/s4/r0", 1, 0), ("c2/s0/r1", "c1/s1/r2", 1, 0),
                 ("c0/s0/r4", "c2/s1/r0", 1, 0)]
    relations += [(f"c0/s0/r{5 + k}", f"c1/s{5 + k}/r0", 1, 0) for k in range(extra)]
    project_map.write_project_map(path, project_map.build_project_map(records, relations))
    return path


def test_a_picked_parts_arrows_end_on_the_closed_tile_that_hides_a_part(tmp_path: Path) -> None:
    """Chapter 1 has 28 small sections, so it stays one closed tile while the heavier chapters 0 and 2 open. Section 0.0
    uses two of its sections, and a third uses Section 0.0. Picked, Section 0.0's arrows to them end on Chapter 1's edge,
    one each way, counting both results, even with Chapter 1 off the stage. Followed from the reading pane, Section 1.1
    opens Chapter 1 to be picked in place. Zoomed out until Chapter 1 closes again, its arrows start on Chapter 1's edge,
    and the one to a section inside Chapter 1 goes."""
    hidden = _hidden_sections(tmp_path / "hidden", 28)
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(30);
      const opened = id => tile(id).getAttribute('class').includes('pm-open');
      const keys = list => list.map(a => a.key).sort();
      assert(tile('c1') && !opened('c1') && !tile('c1/s1') && opened('c0'), 'Chapter 1 is closed and Chapter 0 open');
      await tap('c0/s0');
      let drawn = arrows('c0/s0');
      assert.deepStrictEqual(keys(drawn), ['link:used-by:c1', 'link:uses:c0/s1', 'link:uses:c1', 'link:uses:c2/s1']);
      onEdges(drawn);
      assert.strictEqual(drawn.find(a => a.key === 'link:uses:c1').title, 'Section 0.0 uses 2 results in Chapter 1');
      // Pointing at either section's row in the reading pane lights the arrow they share.
      const row = name => $$('button', $('.pm-reader')).find(button => button.textContent.includes(name));
      for (const name of ['Section 1.1', 'Section 1.2']) {
        emit(row(name), 'mouseenter'); await wait(10);
        assert($('[data-key="link:uses:c1"]').getAttribute('class').includes('pm-link-hover'), name + ' lights the arrow to Chapter 1');
        emit(row(name), 'mouseleave'); await wait(10);
        assert(!$('[data-key="link:uses:c1"]').getAttribute('class').includes('pm-link-hover'), name + ' lets it go');
      }
      // Panned until Chapter 1 leaves the stage, the arrows still end on its edge, off the stage, and stay one each way.
      const canvas = $('.pm-stage').querySelector('svg'), before = box('c1');
      const pan = before.y + before.h / 2 < 400 ? 'ArrowDown' : 'ArrowUp';
      let presses = 0;
      for (; presses < 20 && tile('c1'); presses++) { emit(canvas, 'keydown', {key: pan}); await wait(10); }
      assert(!tile('c1'), 'Chapter 1 leaves the stage');
      const gone = Object.assign({}, before, {y: before.y + (pan === 'ArrowDown' ? -80 : 80) * presses});
      drawn = arrows('c0/s0');
      assert.deepStrictEqual(keys(drawn), ['link:used-by:c1', 'link:uses:c0/s1', 'link:uses:c1', 'link:uses:c2/s1']);
      for (const a of drawn.filter(a => a.key.endsWith(':c1'))) {
        const point = a.from === 'c1' ? a.start : a.end;
        assert(off(gone, point) <= 0.1, a.key + ' ends ' + off(gone, point) + ' off the edge of Chapter 1: ' + a.d);
      }
      // The arrows to Chapter 1, off the stage, and their dots are marked away; the one to Section 0.1 is not.
      const away = key => $('[data-key="' + key + '"]').getAttribute('class').includes('pm-link-away');
      for (const key of ['link:uses:c1', 'flow:uses:c1', 'link:used-by:c1', 'flow:used-by:c1']) assert(away(key), key + ' is away');
      assert(!away('link:uses:c0/s1') && !away('flow:uses:c0/s1'), 'the arrow to Section 0.1 is on the stage');
      // From the reading pane, Section 1.1 is picked where it sits, with Chapter 1 open around it.
      emit(row('Section 1.1'), 'click'); await wait(80);
      assert(opened('c1') && tile('c1/s1').getAttribute('class').includes('pm-picked'), 'Section 1.1 has a tile, picked');
      drawn = arrows('c1/s1');
      assert.deepStrictEqual(keys(drawn), ['link:used-by:c0/s0', 'link:used-by:c2/s0', 'link:uses:c1/s4']);
      onEdges(drawn);
      // Zoomed out until Chapter 1 closes, Section 1.1 shows as Chapter 1: its arrows start there, and the one to
      // Section 1.4, inside Chapter 1 too, goes.
      const zoomOut = $$('button').find(button => button.getAttribute('aria-label') === 'Zoom out');
      for (let step = 0; step < 8; step++) { emit(zoomOut, 'click'); await wait(10); }
      assert(!opened('c1') && !tile('c1/s1'), 'Chapter 1 closes');
      drawn = arrows('c1');
      assert.deepStrictEqual(keys(drawn), ['link:used-by:c0/s0', 'link:used-by:c2/s0']);
      onEdges(drawn);
    """, hidden)


def test_a_picked_parts_arrow_ends_on_the_outermost_closed_tile_around_its_neighbour(tmp_path: Path) -> None:
    """At the opening pose Section 0.0 is open, and Chapter 4, of 28 small sections, closed. Section 0.0.0 uses a
    sub-section of Chapter 4's last section. Picked, its arrow ends on Chapter 4, the outermost closed tile around that
    sub-section, not on the section between them, which the map does not draw."""
    path = tmp_path / "nested"
    sections = (((26, 6, 10), 47, 11), (50, 56), (6, 5), ((30, 30), 45, 14), (1,) * 27 + ((1, 1),))
    project_map.write_project_map(path, project_map.build_project_map(_sectioned(sections), [("c0/s0/s0/r0", "c4/s27/s0/r0", 1, 0)]))
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(30);
      assert(tile('c0/s0/s0') && tile('c4') && !tile('c4/s27'), 'Section 0.0 is open and Chapter 4 closed');
      await tap('c0/s0/s0');
      const drawn = arrows('c0/s0/s0');
      assert.deepStrictEqual(drawn.map(a => a.key), ['link:uses:c4']);
      onEdges(drawn);
    """, path)


def test_a_merged_arrow_counts_at_least_the_results_the_pane_lists(tmp_path: Path) -> None:
    """Section 0.0 uses twelve parts, ten of them in Chapter 1, which stays closed; the reading pane lists only eight,
    seven of Chapter 1's among them. Picked, Section 0.0's arrow to Chapter 1 counts at least those seven results, and
    its arrow to Section 0.1, a part the pane lists with a tile of its own, its one result."""
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(30);
      await tap('c0/s0');
      const drawn = arrows('c0/s0'), title = key => drawn.find(a => a.key === key).title;
      assert.strictEqual(title('link:uses:c1'), 'Section 0.0 uses at least 7 results in Chapter 1');
      assert.strictEqual(title('link:uses:c0/s1'), 'Section 0.0 uses 1 result in Section 0.1');
    """, _hidden_sections(tmp_path / "hidden", 28, extra=8))


def test_a_closed_tile_the_pane_lists_for_its_own_results_counts_at_least_them(tmp_path: Path) -> None:
    """Section 0.0 uses three of Chapter 1's own results and one in a section of it, two results in each of six other
    sections of Chapter 0, and two of Chapter 2's results, which holds no parts. The pane lists eight of those nine
    parts: Chapter 1, by its own results, but not its section. Chapter 1 stays closed, so its tile hides that section,
    and Section 0.0's arrow to it counts at least three results; the arrows to Chapter 2 and to Section 0.1 count
    exactly."""
    path = tmp_path / "own"
    records: list[dict[str, object]] = [{"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False}]
    for chapter in range(3):
        records.append({"id": f"c{chapter}", "kind": "scope", "title": f"Chapter {chapter}", "parent": "roadmap", "result": False})
    for pid, title, parent, size in [(f"c0/s{s}", f"Section 0.{s}", "c0", 30) for s in range(7)] + [
            (f"c1/s{s}", f"Section 1.{s}", "c1", 1) for s in range(28)] + [("c1", "", None, 3), ("c2", "", None, 4)]:
        if parent:
            records.append({"id": pid, "kind": "scope", "title": title, "parent": parent, "result": False})
        records += [{"id": f"{pid}/r{index}", "kind": "node", "title": f"Result {pid}.{index}", "parent": pid, "result": True,
                     "status": "planned"} for index in range(size)]
    relations = [(f"c0/s0/r{k}", f"c1/r{k}", 1, 0) for k in range(3)] + [("c0/s0/r3", "c1/s0/r0", 1, 0)]
    relations += [(f"c0/s0/r{4 + 2 * s + k}", f"c0/s{s}/r{k}", 1, 0) for s in range(1, 7) for k in range(2)]
    relations += [(f"c0/s0/r{20 + k}", f"c2/r{k}", 1, 0) for k in range(2)]
    project_map.write_project_map(path, project_map.build_project_map(records, relations))
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(30);
      assert(tile('c1') && !tile('c1/s0') && tile('c0/s1'), 'Chapter 1 is closed and Chapter 0 open');
      await tap('c0/s0');
      const drawn = arrows('c0/s0'), title = key => drawn.find(a => a.key === key).title;
      assert.strictEqual($$('button', $('.pm-reader').querySelector('.pm-uses')).length, 8, 'the pane lists eight parts');
      assert.strictEqual(title('link:uses:c1'), 'Section 0.0 uses at least 3 results in Chapter 1');
      assert.strictEqual(title('link:uses:c2'), 'Section 0.0 uses 2 results in Chapter 2');
      assert.strictEqual(title('link:uses:c0/s1'), 'Section 0.0 uses 2 results in Section 0.1');
    """, path)


@pytest.mark.parametrize("motion", [False, True], ids=["reduced-motion", "motion"])
def test_a_section_followed_from_the_reading_pane_opens_the_group_around_it(tmp_path: Path, motion: bool) -> None:
    """Chapter 1's 55 sections fall into two groups. Followed from its group's list, Section 1.1 opens the group and is
    picked in place, its arrows on its own edges. At exactly the zoom where the group opens, its height times the zoom
    rounds to 89.99999999999999 against the 90 that opening needs, so the flight aims a hair past it."""
    _walk(tmp_path, _PICKED_ARROWS + r"""
      const land = async () => { if (window.clock !== undefined) { window.clock += 1000; await wait(); } };
      await wait(30); await land();
      const row = name => $$('button', $('.pm-reader')).find(button => button.querySelector('span') &&
        button.querySelector('span').textContent === name);
      emit(row('Section 1.1'), 'click'); await wait(80); await land();
      assert(tile('c1/~1') && tile('c1/~1').getAttribute('class').includes('pm-open'), 'the group opens');
      assert(tile('c1/s1') && tile('c1/s1').getAttribute('class').includes('pm-picked'), 'Section 1.1 has a tile, picked');
      const drawn = arrows('c1/s1');
      assert.deepStrictEqual(drawn.map(a => a.key).sort(), ['link:used-by:c0/s0', 'link:used-by:c2/s0', 'link:uses:c1/s4']);
      for (const a of drawn) {
        const point = a.from === 'c1/s1' ? a.start : a.end;
        assert(off(box('c1/s1'), point) <= 0.1, a.key + ' ends ' + off(box('c1/s1'), point) + ' off the edge of Section 1.1');
      }
    """, _hidden_sections(tmp_path / "hidden", 55), hash="#part=c1%2F~1", before=_MOTION if motion else "")


def _own_statements(path: Path, *, crowd: int = 0, wide: int = 0, nested: bool = False) -> Path:
    """Propositional logic holds Fages's theorem and Compactness straight in it, beside its sections Logic programs and
    Horn formulas. Fages's theorem uses two results in Logic programs, one only in its proof, and one in Sets, another
    region; a Horn formula and a first-order result use Compactness. First-order logic holds results only. ``crowd``
    more sections each use Logic programs once and are used by Fages's theorem, and with any of them Compactness uses
    Logic programs too. Fages's theorem uses a result in each of ``wide`` sections of Sets. ``nested`` puts Basics
    straight in Logic, where it uses Fages's theorem."""
    records: list[dict[str, object]] = [
        {"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False},
        {"id": "logic", "kind": "scope", "title": "Logic", "parent": "roadmap", "result": False},
        {"id": "logic/pl", "kind": "scope", "title": "Propositional logic", "parent": "logic", "result": False},
        {"id": "logic/pl/programs", "kind": "scope", "title": "Logic programs", "parent": "logic/pl", "result": False},
        {"id": "logic/pl/horn", "kind": "scope", "title": "Horn formulas", "parent": "logic/pl", "result": False},
        {"id": "logic/fol", "kind": "scope", "title": "First-order logic", "parent": "logic", "result": False},
        {"id": "sets", "kind": "scope", "title": "Sets", "parent": "roadmap", "result": False},
    ]
    records += [{"id": f"logic/pl/c{k}", "kind": "scope", "title": f"Clauses {k}", "parent": "logic/pl", "result": False}
                for k in range(crowd)]
    records += [{"id": f"sets/t{k}", "kind": "scope", "title": f"Set theory {k}", "parent": "sets", "result": False}
                for k in range(wide)]
    results = [("logic/pl/fages", "Fages's theorem", "fully_proved"), ("logic/pl/compact", "Compactness", "fully_proved")]
    results += [(f"logic/pl/programs/p{k}", f"Program {k}", "planned") for k in range(3)]
    results += [(f"logic/pl/horn/h{k}", f"Horn formula {k}", "planned") for k in range(2)]
    results += [(f"logic/fol/f{k}", f"First-order {k}", "planned") for k in range(2)]
    results += [(f"sets/s{k}", f"Set {k}", "planned") for k in range(2)]
    results += [(f"logic/pl/c{k}/r", f"Clause {k}", "planned") for k in range(crowd)]
    results += [(f"sets/t{k}/x", f"Set theory result {k}", "planned") for k in range(wide)]
    results += [("logic/basics", "Basics", "planned")] if nested else []
    records += [{"id": node, "kind": "node", "title": title, "parent": node.rsplit("/", 1)[0], "result": True, "status": status}
                for node, title, status in results]
    relations = [("logic/pl/fages", "logic/pl/programs/p0", 1, 0), ("logic/pl/fages", "logic/pl/programs/p1", 0, 1),
                 ("logic/pl/fages", "sets/s0", 1, 0), ("logic/pl/horn/h0", "logic/pl/compact", 1, 0),
                 ("logic/fol/f0", "logic/pl/compact", 1, 0)]
    relations += [(f"logic/pl/c{k}/r", "logic/pl/programs/p2", 1, 0) for k in range(crowd)]
    relations += [("logic/pl/fages", f"logic/pl/c{k}/r", 0, 1) for k in range(crowd)]
    relations += [("logic/pl/compact", "logic/pl/programs/p0", 1, 0)] if crowd else []
    relations += [("logic/pl/fages", f"sets/t{k}/x", 1, 0) for k in range(wide)]
    relations += [("logic/basics", "logic/pl/fages", 1, 0)] if nested else []
    project_map.write_project_map(path, project_map.build_project_map(records, relations))
    return path


def test_a_folders_own_results_are_picked_as_a_part_with_arrows_to_its_sections(tmp_path: Path) -> None:
    """#884: the server files no link between a folder's own results and its sections. A click beside their cards picks
    them as a part: the pane lists, and arrows join, what they build on and what uses them, inside the folder and out,
    and each section lists them in turn. A second click opens them, and the address it leaves opens them again."""
    own = _own_statements(tmp_path / "own")
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(30);
      const names = role => $$('button', $('.pm-reader').querySelector('.pm-' + role))
        .map(button => button.querySelector('.pm-link-name').querySelector('span').textContent);
      const keys = list => list.map(a => a.key).sort();
      const marked = (id, name) => tile(id).getAttribute('class').split(' ').includes(name);
      assert.deepStrictEqual($$('.pm-own').map(node => node.getAttribute('data-part')), ['logic/pl#results']);
      await tap('logic/pl#results');
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Propositional logic itself');
      assert(marked('logic/pl#results', 'pm-picked') && marked('logic/pl/programs', 'pm-uses') && marked('logic/pl/horn', 'pm-used-by'));
      assert.deepStrictEqual(names('uses'), ['Logic programs', 'Sets']);
      assert.deepStrictEqual(names('used-by'), ['Horn formulas', 'First-order logic']);
      let drawn = arrows('logic/pl#results');
      assert.deepStrictEqual(keys(drawn), ['link:used-by:logic/fol', 'link:used-by:logic/pl/horn', 'link:uses:logic/pl/programs', 'link:uses:sets']);
      assert.strictEqual(drawn.find(a => a.key === 'link:uses:logic/pl/programs').title, 'Propositional logic itself uses 2 results in Logic programs');
      onEdges(drawn.filter(a => a.key.includes('logic/pl/')));
      // Logic programs lists them as using it, with an arrow back.
      await tap('logic/pl/programs');
      assert.deepStrictEqual(names('used-by'), ['Propositional logic itself']);
      assert(marked('logic/pl#results', 'pm-used-by'));
      drawn = arrows('logic/pl/programs');
      assert.deepStrictEqual(keys(drawn), ['link:used-by:logic/pl#results']);
      onEdges(drawn);
      // It counts their results that use it, once each; its row lights their box.
      assert.deepStrictEqual($$('button', $('.pm-reader').querySelector('.pm-used-by')).map(button => button.title),
        ['1 result in Propositional logic itself uses it']);
      const row = $('.pm-reader').querySelector('.pm-used-by').querySelector('button');
      emit(row, 'mouseenter'); await wait(10);
      assert(marked('logic/pl#results', 'pm-link-hover'), 'their box lights with its row');
      emit(row, 'mouseleave'); await wait(10);
      // Horn formulas lists them as what it builds on.
      await tap('logic/pl/horn');
      assert.deepStrictEqual(names('uses'), ['Propositional logic itself']);
      assert.deepStrictEqual($$('button', $('.pm-reader').querySelector('.pm-uses')).map(button => button.title),
        ['Uses 1 result in Propositional logic itself']);
      assert.deepStrictEqual(keys(arrows('logic/pl/horn')), ['link:uses:logic/pl#results']);
      // Picked again, a second click opens them, and the address names them.
      await tap('logic/pl#results'); await tap('logic/pl#results');
      assert(marked('logic/pl#results', 'pm-focus'), 'opened, their box is the focus');
      assert.strictEqual(location.hash, '#part=' + encodeURIComponent('logic/pl#results'));
      assert.deepStrictEqual($$('li', $('.pm-trail')).map(li => li.textContent), ['Library', 'Logic', 'Propositional logic', 'Propositional logic itself']);
    """, own, hash="#part=logic%2Fpl")
    _walk(tmp_path, r"""
      await wait(40);
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Propositional logic itself');
      assert(!$('.pm-hint').classList.contains('pm-hint-strong'), $('.pm-hint').textContent);
      // Fages's card counts the links it makes outside the folder's own results, as cards count those into them.
      assert.strictEqual($('[data-key="cm:logic/pl/fages"]').textContent, 'uses 3 elsewhere');
      assert.strictEqual($('[data-key="cm:logic/pl/compact"]').textContent, 'used 2× elsewhere');
      // Their pane ends with their most-used results, as a part's does.
      const most = $('.pm-reader').querySelector('details.pm-more');
      assert.strictEqual(most.querySelector('summary').textContent, 'Most-used results (1)');
      assert.deepStrictEqual($$('li', most).map(li => [li.querySelector('span').textContent, li.querySelector('small').textContent]),
        [['Compactness', 'used 2 times']]);
    """, own, hash="#part=logic%2Fpl%23results")
    # A folder that holds results only keeps them as its whole content, with no part of their own.
    _walk(tmp_path, r"""
      await wait(40);
      const drawn = id => $$('.pm-part').find(node => node.getAttribute('data-part') === id);
      assert(drawn('logic/fol').getAttribute('class').includes('pm-open'));
      assert.strictEqual($$('.pm-card').filter(card => card.getAttribute('data-result').startsWith('logic/fol/')).length, 2);
      assert(!drawn('logic/fol#results'), 'its results are no part of their own');
    """, own, hash="#part=logic%2Ffol")


_RESIZE = "window.ResizeObserver = class { constructor(run) { window.resizeNow = run; } observe() {} };"


def test_a_folders_own_results_opened_by_a_second_click_keep_their_arrows_as_the_reader_moves(tmp_path: Path) -> None:
    """Propositional logic itself, opened by a second click, keeps its arrows and the reading pane through a 1 px scroll
    and a scroll each way, though its box is no part that the map visits as it draws."""
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(30);
      const keys = list => list.map(a => a.key).sort(), title = () => $('.pm-reader').querySelector('h2').textContent;
      await tap('logic/pl#results'); await tap('logic/pl#results');
      const drawn = keys(arrows('logic/pl#results'));
      assert.strictEqual(title(), 'Propositional logic itself');
      assert(drawn.length > 0, 'opened, they have arrows');
      for (const dy of [1, 20, -21]) {
        emit($('.pm-stage').querySelector('svg'), 'wheel', {deltaX: 0, deltaY: dy}); await wait(20);
        assert.deepStrictEqual(keys(arrows('logic/pl#results')), drawn, 'scrolled ' + dy + ', the same arrows');
        assert.strictEqual(title(), 'Propositional logic itself', 'scrolled ' + dy + ', the pane');
      }
    """, _own_statements(tmp_path / "own"), hash="#part=logic%2Fpl")


def test_a_section_lists_a_folders_own_results_by_count_within_the_eight_the_server_names(tmp_path: Path) -> None:
    """Nine sections use Logic programs once each, so the server names eight. Two of Propositional logic's own results
    use it, so they come first, the last of the eight goes and the count takes them in; their own pane counts the
    results they use there once each, and lists eight of the eleven parts they build on. A card's status line shows each
    of its parts whole or not at all."""
    crowd = _own_statements(tmp_path / "crowd", crowd=9)
    _walk(tmp_path, r"""
      await wait(40);
      const section = $('.pm-reader').querySelector('.pm-used-by');
      assert.strictEqual(section.querySelector('h3').textContent, 'Used by · 10 parts');
      assert.deepStrictEqual($$('.pm-link-name', section).map(name => name.querySelector('span').textContent),
        ['Propositional logic itself'].concat([0, 1, 2, 3, 4, 5, 6].map(k => 'Clauses ' + k)));
      assert.strictEqual(section.querySelector('p.pm-empty').textContent, 'The 8 with the most links are listed.');
      emit($$('button', section)[0], 'click'); await wait(80);
      const uses = $('.pm-reader').querySelector('.pm-uses');
      assert.strictEqual(uses.querySelector('button').title, 'Uses 2 results in Logic programs');
      assert.strictEqual(uses.querySelector('h3').textContent, 'Builds on · 11 parts');
      assert.strictEqual($$('button', uses).length, 8);
    """, crowd, hash="#part=logic%2Fpl%2Fprograms")
    _walk(tmp_path, r"""
      await wait(40);
      // Compactness is used twice outside its box and uses one result there: both, or the first alone, whole.
      const meta = $('[data-key="cm:logic/pl/compact"]').textContent;
      assert(['used 2× elsewhere', 'used 2× elsewhere · uses 1 elsewhere'].includes(meta), meta);
    """, crowd, hash="#part=logic%2Fpl%23results")


def test_a_folders_own_results_followed_from_a_section_stay_one_row_after_a_repack(tmp_path: Path) -> None:
    """Followed from Logic programs' pane, Propositional logic's own results are picked in place. After the stage turns
    and the world is packed again, Logic programs still lists them once, and Back picks them again."""
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(30);
      await tap('logic/pl/programs');
      const row = (role, name) => $$('button', $('.pm-reader').querySelector('.pm-' + role))
        .find(button => button.querySelector('span').textContent === name);
      const picked = () => tile('logic/pl#results').getAttribute('class').split(' ').includes('pm-picked');
      window.Element.prototype.getBoundingClientRect = () => new window.DOMRect(0, 0, 600, 900);
      window.resizeNow(); await wait(20);
      emit(row('used-by', 'Propositional logic itself'), 'click'); await wait(80);
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Propositional logic itself');
      assert(picked(), 'picked in place');
      emit(row('uses', 'Logic programs'), 'click'); await wait(80);
      assert.deepStrictEqual($$('button', $('.pm-reader').querySelector('.pm-used-by')).map(button => button.title),
        ['1 result in Propositional logic itself uses it']);
      history.back(); await wait(40);
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Propositional logic itself');
      assert(picked(), 'Back picks them again');
    """, _own_statements(tmp_path / "own"), hash="#part=logic%2Fpl", before=_RESIZE)


def test_a_folders_own_results_opened_on_a_narrow_stage_keep_no_outline_across_it(tmp_path: Path) -> None:
    """Opened on a narrow stage, a folder's own results are wider than it: their box is marked so, which takes away
    the outline it would draw across the stage, as on a part."""
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(30);
      window.Element.prototype.getBoundingClientRect = () => new window.DOMRect(0, 0, 390, 700);
      window.resizeNow(); await wait(20);
      await tap('logic/pl#results'); await tap('logic/pl#results');
      const b = box('logic/pl#results'), classes = tile('logic/pl#results').getAttribute('class').split(' ');
      assert(b.x <= 0 && b.x + b.w >= 390, 'their box spans the stage: ' + JSON.stringify(b));
      assert(classes.includes('pm-focus') && classes.includes('pm-stage-wide'), classes.join(' '));
    """, _own_statements(tmp_path / "own"), hash="#part=logic%2Fpl", before=_RESIZE)


def test_a_folder_opens_with_a_card_of_its_own_results_whole_on_the_stage(tmp_path: Path) -> None:
    """With nine more sections, Propositional logic's own results use all but Horn formulas, so their box comes late in
    the folder's order. On a small stage the camera that opens the folder comes closer than its fit and holds its
    top-left corner; it comes no closer than keeps one of their cards whole on the stage."""
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(40);
      const whole = ['logic/pl/fages', 'logic/pl/compact'].filter(id => {
        const node = $('.pm-result[data-result="' + id + '"]');
        if (!node) return false;
        const [x, y, w, h] = ['x', 'y', 'width', 'height'].map(name => +node.querySelector('rect').getAttribute(name));
        return x >= 0 && y >= 0 && x + w <= 600 && y + h <= 400;
      });
      assert(whole.length >= 1, 'no card of the own results is whole on the stage');
    """, _own_statements(tmp_path / "own", crowd=9), hash="#part=logic%2Fpl",
          before="window.Element.prototype.getBoundingClientRect = () => new window.DOMRect(0, 0, 600, 400);")


def test_a_folders_own_results_name_the_same_parts_however_the_map_was_reached(tmp_path: Path) -> None:
    """Fages's theorem uses a result in each of ten sections of Sets. Their pane lists the same parts, each at the depth
    of the folder's sections, whether the map was reached by an address, which loads search first, or by clicks, which
    do not: the titles the map has not loaded come with search."""
    wide = _own_statements(tmp_path / "wide", wide=10)
    expected = ["Logic programs", "Sets"] + [f"Set theory {k}" for k in range(6)]
    pane = _PICKED_ARROWS + r"""
      await wait(40);
      %s
      await wait(80);
      const uses = $('.pm-reader').querySelector('.pm-uses');
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Propositional logic itself');
      assert.strictEqual(uses.querySelector('h3').textContent, 'Builds on · 12 parts');
      assert.deepStrictEqual($$('.pm-link-name', uses).map(name => name.querySelector('span').textContent), %s);
    """
    _walk(tmp_path, pane % ("await tap('logic/pl#results');", json.dumps(expected)), wide, hash="#part=logic%2Fpl")
    clicks = "await tap('logic/pl'); await tap('logic/pl'); await tap('logic/pl#results');"
    _walk(tmp_path, pane % (clicks, json.dumps(expected)), wide, hash="#part=logic")


def test_a_folders_own_results_link_with_the_own_results_of_the_folder_around_it(tmp_path: Path) -> None:
    """Basics, straight in Logic, uses Fages's theorem, straight in Propositional logic. Propositional logic's own results
    list Logic's own results as using them, with an arrow from their box, and those list the section that holds Fages's
    theorem, at their own depth."""
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(30);
      const names = role => $$('button', $('.pm-reader').querySelector('.pm-' + role))
        .map(button => button.querySelector('.pm-link-name').querySelector('span').textContent);
      await tap('logic/pl#results');
      assert.deepStrictEqual(names('used-by'), ['Horn formulas', 'Logic itself', 'First-order logic']);
      assert(arrows('logic/pl#results').some(a => a.key === 'link:used-by:logic#results'), 'an arrow from Logic itself');
      const row = $$('button', $('.pm-reader').querySelector('.pm-used-by'))
        .find(button => button.textContent.startsWith('Logic itself'));
      emit(row, 'click'); await wait(80);
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Logic itself');
      assert.deepStrictEqual(names('uses'), ['Propositional logic']);
    """, _own_statements(tmp_path / "nested", nested=True), hash="#part=logic%2Fpl")


def test_picking_a_folder_whose_own_results_link_far_reads_no_search_file(tmp_path: Path) -> None:
    """Fages's theorem uses a result in each of twelve sections of Sets, so Propositional logic's own results name parts
    the map has no title for until search loads. Opening Logic and picking Propositional logic reads no search file:
    the own results get their titles only when their pane shows."""
    wide = _own_statements(tmp_path / "wide", wide=12)
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(40);
      await tap('logic/pl');
      await wait(40);
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Propositional logic');
      assert(net.log.filter(name => name.startsWith('parts/')).length >= 2, 'part files: ' + net.log.join(' '));
      assert(!net.log.includes('search.json'), 'search.json was read: ' + net.log.join(' '));
    """, wide, hash="#part=logic")


def _kinds(path: Path) -> Path:
    """Notes holds twenty results straight in it, beside its sections Users and Used, in a project that tracks no Lean,
    so a card's status line starts with the result's kind. Their kinds are 1, 3, ..., 39 letters long. The twelve
    results in Users use each of them, and each uses the three in Used."""
    kinds = range(1, 40, 2)
    records: list[dict[str, object]] = [
        {"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False},
        {"id": "notes", "kind": "scope", "title": "Notes", "parent": "roadmap", "result": False},
        {"id": "notes/members", "kind": "scope", "title": "Users", "parent": "notes", "result": False},
        {"id": "notes/used", "kind": "scope", "title": "Used", "parent": "notes", "result": False},
    ]
    records += [{"id": f"notes/k{n}", "kind": "node", "title": f"Note {n}", "parent": "notes", "result": True,
                 "status": "planned", "caption": "k" * n} for n in kinds]
    records += [{"id": f"notes/members/u{k}", "kind": "node", "title": f"User {k}", "parent": "notes/members", "result": True,
                 "status": "planned", "caption": "Use"} for k in range(12)]
    records += [{"id": f"notes/used/v{k}", "kind": "node", "title": f"Used {k}", "parent": "notes/used", "result": True,
                 "status": "planned", "caption": "Fact"} for k in range(3)]
    relations = [(f"notes/members/u{k}", f"notes/k{n}", 1, 0) for k in range(12) for n in kinds]
    relations += [(f"notes/k{n}", f"notes/used/v{k}", 1, 0) for n in kinds for k in range(3)]
    project_map.write_project_map(path, project_map.build_project_map(records, relations, tracks_lean=False))
    return path


def test_a_cards_status_line_stops_at_the_first_part_that_does_not_fit(tmp_path: Path) -> None:
    """A card's status line names the result's kind, how often it is used outside its box and how many results it uses
    there, each whole or not at all. The line stops at the first part that does not fit, so no part shows without those
    before it. Notes' kinds run long enough that some card has room for its kind and the last part, but not for the
    middle one."""
    script = dict(render._map_assets("Library"))[site_files.MAP_SCRIPT]
    em = re.search(r"CARD_META_EM = ([\d.]+)", script)
    assert em, "the map script names no CARD_META_EM"
    _walk(tmp_path, f"const EM = {em.group(1)};\n" + r"""
      await wait(40);
      let seen = 0, skips = 0;
      for (const card of $$('.pm-card').filter(node => /^notes\/k\d+$/.test(node.getAttribute('data-result')))) {
        const id = card.getAttribute('data-result'), meta = $('[data-key="cm:' + id + '"]');
        if (!meta) continue;
        seen++;
        // As drawCard counts the characters a status line holds.
        const chars = Math.max(4, Math.floor((+card.querySelector('rect').getAttribute('width') - 20) / EM));
        const parts = ['k'.repeat(+id.slice('notes/k'.length)), 'used 12× elsewhere', 'uses 3 elsewhere'];
        let line = parts[0];
        for (const text of parts.slice(1)) { if (line.length + 3 + text.length > chars) break; line += ' · ' + text; }
        const shown = line.length > chars ? line.slice(0, Math.max(1, chars - 1)) + '…' : line;
        assert.strictEqual(meta.textContent, shown, id + ' with room for ' + chars + ' characters');
        if (parts[0].length + 3 + parts[1].length > chars && parts[0].length + 3 + parts[2].length <= chars) skips++;
      }
      assert(skips, seen + ' status lines, none with room for the last part but not the middle one');
    """, _kinds(tmp_path / "kinds"), hash="#part=notes%23results")


def test_an_arrow_between_neighbours_keeps_off_a_folders_own_results(tmp_path: Path) -> None:
    """Chapter 0 holds three results straight in it, beside two sections of 13 and 38 results, which use each other.
    Three children are too few for layers (#906), so they keep their strips: the chapter's own results and Section 0.3
    side by side, over Section 0.4. The pair's arrows run along the gap between them, which the chapter's own results
    face from beside Section 0.3: they keep off that stretch, as off any part's."""
    path = tmp_path / "chapter"
    sizes = {3: 13, 4: 38}
    records: list[dict[str, object]] = [
        {"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False},
        {"id": "c0", "kind": "scope", "title": "Chapter 0", "parent": "roadmap", "result": False},
    ]
    records += [{"id": f"c0/r{k}", "kind": "node", "title": f"Chapter 0, result {k}", "parent": "c0", "result": True,
                 "status": "planned"} for k in range(3)]
    for s, size in sizes.items():
        records.append({"id": f"c0/s{s}", "kind": "scope", "title": f"Section 0.{s}", "parent": "c0", "result": False})
        records += [{"id": f"c0/s{s}/r{k}", "kind": "node", "title": f"Section 0.{s}, result {k}", "parent": f"c0/s{s}",
                     "result": True, "status": "planned"} for k in range(size)]
    relations = [("c0/s3/r0", "c0/s4/r0", 1, 0), ("c0/s4/r1", "c0/s3/r1", 1, 0)]
    project_map.write_project_map(path, project_map.build_project_map(records, relations))
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(30);
      assert(tile('c0#results') && tile('c0/s3') && tile('c0/s4'), 'the chapter is open, with its own results');
      // Strips draw their kept link at rest too, one side of the pair.
      const resting = $$('path[data-key^="proute:"]').filter(path => !path.closest('.pm-ghost')).map(path => path.dataset.key.slice(7).split('>').sort());
      assert.deepStrictEqual(resting, [['c0/s3', 'c0/s4']]);
      await tap('c0/s3');
      const drawn = arrows('c0/s3').filter(a => a.from === 'c0/s4' || a.to === 'c0/s4');
      const arrow = role => drawn.find(a => a.key === 'link:' + role + ':c0/s4');
      assert.deepStrictEqual(drawn.map(a => a.key).sort(), ['link:used-by:c0/s4', 'link:uses:c0/s4']);
      onEdges(drawn);
      for (const a of drawn) {
        assert(length(a.start, a.end) >= 24, a.key + ' is ' + length(a.start, a.end) + ' long');
        alongGap(a);
        clearAcross(a);
      }
      apart(arrow('uses'), arrow('used-by'));
    """, path, hash="#part=c0")


@pytest.mark.parametrize(("tiny", "light"), [(18, 80), (26, 10)], ids=["chapter-sets-the-zoom", "section-width-sets-it"])
def test_a_subsection_followed_from_the_reading_pane_opens_every_part_around_it(tmp_path: Path, tiny: int, light: int) -> None:
    """Chapter 1 holds ``tiny`` one-result sections and a last section of two subsections; Chapters 0 and 2 hold two
    sections of ``light`` results each. The first subsection uses Section 0.0, and Section 2.1 uses it, so its
    neighbourhood spans the map. Followed from its section's list, it opens every part around it and is picked in place.
    With 18 sections, Chapter 1's narrow sections need the closest zoom; with 26, the subsections' section is too narrow
    to open any further out."""
    path, last = tmp_path / "nested", f"c1/s{tiny}"
    records: list[dict[str, object]] = [{"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False}]
    parts = [(f"c{c}", f"Chapter {c}", "roadmap", 0) for c in range(3)]
    parts += [(f"c{c}/s{s}", f"Section {c}.{s}", f"c{c}", light) for c in (0, 2) for s in range(2)]
    parts += [(f"c1/s{s}", f"Section 1.{s}", "c1", 1) for s in range(tiny)] + [(last, f"Section 1.{tiny}", "c1", 0)]
    parts += [(f"{last}/t{t}", f"Subsection 1.{tiny}.{t}", last, size) for t, size in enumerate((20, 5))]
    for pid, title, parent, size in parts:
        records.append({"id": pid, "kind": "scope", "title": title, "parent": parent, "result": False})
        records += [{"id": f"{pid}/r{index}", "kind": "node", "title": f"{title}, result {index}", "parent": pid, "result": True,
                     "status": "planned"} for index in range(size)]
    relations = [(f"{last}/t0/r0", "c0/s0/r0", 1, 0), ("c2/s1/r0", f"{last}/t0/r1", 1, 0)]
    project_map.write_project_map(path, project_map.build_project_map(records, relations))
    setup = {"SECTION": last, "SUB": f"{last}/t0", "NAME": f"Subsection 1.{tiny}.0"}
    _walk(tmp_path, _PICKED_ARROWS + "".join(f"const {name} = {json.dumps(value)};\n" for name, value in setup.items()) + r"""
      await wait(30);
      const row = name => $$('button', $('.pm-reader')).find(button => button.querySelector('span') &&
        button.querySelector('span').textContent === name);
      emit(row(NAME), 'click'); await wait(80);
      for (const id of ['c1', SECTION]) assert(tile(id) && tile(id).getAttribute('class').includes('pm-open'), id + ' opens');
      assert(tile(SUB) && tile(SUB).getAttribute('class').includes('pm-picked'), 'the subsection has a tile, picked');
      const drawn = arrows(SUB);
      assert.deepStrictEqual(drawn.map(a => a.key.split(':')[1]).sort(), ['used-by', 'uses']);
      for (const a of drawn) {
        const point = a.from === SUB ? a.start : a.end;
        assert(off(box(SUB), point) <= 0.1, a.key + ' ends ' + off(box(SUB), point) + ' off the edge of the subsection');
      }
    """, path, hash="#part=" + last.replace("/", "%2F"))


def test_a_part_opened_by_a_second_click_keeps_an_arrow_to_each_neighbour_on_the_stage(tmp_path: Path) -> None:
    """Opened by a second click, Section 0.0 fills the stage and its neighbours lie off it. It keeps one arrow each way
    to each tile its listed neighbours show as, its own end 40 px inside the stage, and 84 px from its top and foot,
    clear of the title pinned at the top and of the hint and the zoom tools, so each arrow shows on its neighbour's
    side. Scrolled a pixel at a time until its top edge leaves the stage and its title pins, its ends move no more than
    2 px a step and keep to those margins. Zoomed out until another part fills the view, it has none, and zoomed back
    in, the same arrows. Opened again, the same arrows; a click inside it picks it there, and they stay on the stage;
    Escape lets go of them, and going up a level brings none back."""
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(30);
      const listed = role => $$('.pm-link-name', $('.pm-reader').querySelector('.pm-links.pm-' + role))
        .map(name => name.querySelector('span').textContent.replace(/^Section (\d+)\.(\d+)$/, 'c$1/s$2'));
      const covers = (tile, id) => id === tile || id.startsWith(tile + '/');
      // The margins: 40 px at the sides, and 84 px at the top, clear of the title pinned there, and at the foot.
      const onStage = (list, home = 'c0/s0') => list.forEach(a => {
        const [x, y] = a.from === home ? a.start : a.end, [u, v] = a.from === home ? a.end : a.start;
        assert(x >= 39.9 && x <= 1160.1 && y >= 83.9 && y <= 716.1, a.key + ' ends inside the margins, at ' + [x, y]);
        assert(u < 0 || u > 1200 || v < 0 || v > 800, a.key + ' reaches a neighbour off the stage, at ' + [u, v]);
      });
      const goInside = async () => { await tap('c0/s0'); await tap('c0/s0'); };
      await goInside();
      assert.strictEqual(decodeURIComponent(location.hash), '#part=c0/s0');
      assert(!tile('c0/s0').getAttribute('class').includes('pm-picked'), 'opening lets go of the pick');
      const drawn = arrows('c0/s0'), keys = list => list.map(a => a.key).sort();
      for (const role of ['uses', 'used-by']) {
        const tiles = drawn.filter(a => a.key.startsWith('link:' + role + ':')).map(a => a.key.split(':')[2]);
        assert(listed(role).length > 0, 'the pane lists what Section 0.0 ' + role);
        for (const id of listed(role)) assert.strictEqual(tiles.filter(t => covers(t, id)).length, 1, role + ' ' + id + ': ' + tiles);
        for (const t of tiles) assert(listed(role).some(id => covers(t, id)), role + ' ' + t + ' stands for no listed part');
      }
      onStage(drawn);
      // Scrolled a pixel at a time until its top edge leaves the stage and its title pins, its ends move on.
      const canvas = $('.pm-stage').querySelector('svg'), homeEnd = a => a.from === 'c0/s0' ? a.start : a.end;
      assert($('.pm-pin').hidden, 'its title shows in place');
      let last = new Map(drawn.map(a => [a.key, homeEnd(a)])), worst = 0;
      for (let step = 0; step < 160; step++) {
        emit(canvas, 'wheel', {deltaX: 0, deltaY: 1}); await wait(10);
        const now = new Map(arrows('c0/s0').map(a => [a.key, homeEnd(a)]));
        for (const [key, point] of now) worst = Math.max(worst, length(point, last.get(key)));
        last = now;
      }
      assert(!$('.pm-pin').hidden, 'its title pins');
      assert(worst <= 2, 'an end moved ' + worst.toFixed(1) + ' px in a 1 px scroll');
      assert.deepStrictEqual(keys(arrows('c0/s0')), keys(drawn), 'scrolled, the same arrows');
      onStage(arrows('c0/s0'));
      assert(arrows('c0/s0').some(a => Math.abs(homeEnd(a)[1] - 84) <= 0.1), 'an end keeps to the top margin');
      const zoomOut = $$('button').find(button => button.getAttribute('aria-label') === 'Zoom out');
      for (let step = 0; step < 3; step++) { emit(zoomOut, 'click'); await wait(10); }
      assert.strictEqual(arrows('c0/s0').length, 0, 'zoomed out, no arrows');
      const zoomIn = $$('button').find(button => button.getAttribute('aria-label') === 'Zoom in');
      for (let step = 0; step < 3; step++) { emit(zoomIn, 'click'); await wait(10); }
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Section 0.0');
      assert.deepStrictEqual(keys(arrows('c0/s0')), keys(drawn), 'zoomed back in, the same arrows');
      await goInside();
      assert.deepStrictEqual(keys(arrows('c0/s0')), keys(drawn), 'opened again, the same arrows');
      await tap('c0/s0');
      assert(tile('c0/s0').getAttribute('class').includes('pm-picked'), 'a click inside picks it');
      assert.deepStrictEqual(keys(arrows('c0/s0')), keys(drawn), 'picked inside, the same arrows');
      onStage(arrows('c0/s0'));
      emit(document, 'keydown', {key: 'Escape'}); await wait(40);
      assert.strictEqual(arrows('c0/s0').length, 0, 'after Escape, no arrows');
      // Opened again, then a result in it found from the search box: once Escape lets go of the result, no arrows.
      await goInside();
      (await open('Result 0.0.1')).blur();
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Result 0.0.1');
      emit(document, 'keydown', {key: 'Escape'}); await wait(40);
      assert.strictEqual(arrows('c0/s0').length, 0, 'after a selection, no arrows');
      // Up in Chapter 0, no arrows; there Section 0.1 opened: Section 0.0 lies off the stage to its right, and that
      // arrow ends inside the stage on that side too.
      emit(document, 'keydown', {key: 'Escape'}); await wait(40);
      assert.strictEqual(arrows('c0/s0').length, 0, 'up a level, no arrows');
      await tap('c0/s1'); await tap('c0/s1');
      const right = arrows('c0/s1').find(a => a.key === 'link:used-by:c0/s0');
      assert(right && right.start[0] > 600, 'Section 0.1 opened has its arrow out to Section 0.0, on the right');
      onStage(arrows('c0/s1'), 'c0/s1');
    """, _hidden_sections(tmp_path / "hidden", 28))


def _short_and_narrow(path: Path, linked: bool = False) -> Path:
    """Chapter 0 holds a section of 50 results and one of 1, which its packing draws tall and narrow; Chapter 1 one of 20
    and one of 2, drawn wide and short; Chapter 2 one of 50 and one of 3. In each chapter the first section uses the
    second. ``linked``: Section 2.0 also uses Section 0.1, and Section 1.0 uses Section 2.1, which draws Chapter 2 tall."""
    records: list[dict[str, object]] = [{"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False}]
    for chapter, sizes in enumerate(((50, 1), (20, 2), (50, 3))):
        records.append({"id": f"c{chapter}", "kind": "scope", "title": f"Chapter {chapter}", "parent": "roadmap", "result": False})
        for section, size in enumerate(sizes):
            pid = f"c{chapter}/s{section}"
            records.append({"id": pid, "kind": "scope", "title": f"Section {chapter}.{section}", "parent": f"c{chapter}",
                            "result": False})
            records += [{"id": f"{pid}/r{index}", "kind": "node", "title": f"Result {chapter}.{section}.{index}", "parent": pid,
                         "result": True, "status": "planned"} for index in range(size)]
    relations = [(f"c{chapter}/s0/r0", f"c{chapter}/s1/r0", 1, 0) for chapter in range(3)]
    relations += [("c2/s0/r1", "c0/s1/r0", 1, 0), ("c1/s0/r0", "c2/s1/r0", 1, 0)] if linked else []
    project_map.write_project_map(path, project_map.build_project_map(records, relations))
    return path


@pytest.mark.parametrize(("section", "under"), [("c0/s1", 0.2), ("c1/s1", 0.45)], ids=["tall-and-narrow", "wide-and-short"])
def test_a_part_opened_over_less_than_half_the_stage_keeps_its_arrows_as_the_reader_moves_inside_it(
        tmp_path: Path, section: str, under: float) -> None:
    """Section 0.1 opens tall and narrow, over less than a fifth of the stage, and Section 1.1 wide and short, each under
    the 45% another part needs to be the one the view is in. Opened by a second click, each keeps its arrow and the pane
    through a 1 px scroll, a scroll each way, a zoom step in and back out, and a pinch to 0.8 of its size, which leaves
    more than 45% of what its opening showed of it on the stage. Section 1.1 pinched to 0.6, which leaves less, has no
    arrow, though it stays open. Scrolled 200 px across its short side, so it lies more than 40 px further from the
    stage's centre than its opening left it, it hands the view on, and scrolled back it has it again. A step further out
    hands the view on, with no arrow, and a step back in brings it back. Escape then goes up to its chapter."""
    _walk(tmp_path, _PICKED_ARROWS + f"const SECTION = {json.dumps(section)}, UNDER = {under};\n" + r"""
      await wait(30);
      const keys = list => list.map(a => a.key).sort(), title = () => $('.pm-reader').querySelector('h2').textContent;
      const name = SECTION.replace(/^c(\d+)\/s(\d+)$/, 'Section $1.$2'), canvas = $('.pm-stage').querySelector('svg');
      const button = label => $$('button').find(node => node.getAttribute('aria-label') === label);
      await tap(SECTION); await tap(SECTION);
      assert.strictEqual(decodeURIComponent(location.hash), '#part=' + SECTION);
      const b = box(SECTION), share = Math.min(b.w, 1200) * Math.min(b.h, 800) / (1200 * 800), drawn = keys(arrows(SECTION));
      assert(share < UNDER, name + ' opens over ' + share.toFixed(2) + ' of the stage: ' + JSON.stringify(b));
      assert(drawn.length > 0, name + ' opened has arrows');
      const same = label => {
        assert.deepStrictEqual(keys(arrows(SECTION)), drawn, label + ', the same arrows');
        assert.strictEqual(title(), name, label + ', the pane shows ' + name);
      };
      emit(canvas, 'wheel', {deltaX: 0, deltaY: 1}); await wait(20); same('scrolled 1 px');
      for (const [dx, dy] of [[0, 20], [0, -40], [0, 20], [20, 0], [-40, 0], [20, 0]]) {
        emit(canvas, 'wheel', {deltaX: dx, deltaY: dy}); await wait(20); same('scrolled ' + [dx, dy]);
      }
      emit(button('Zoom in'), 'click'); await wait(20); same('a step in');
      emit(button('Zoom out'), 'click'); await wait(20); same('a step back out');
      // A pinch to 0.8 of the size keeps more than 45% of what showed; one to 0.6 keeps less.
      const pinch = deltaY => emit(canvas, 'wheel', {deltaX: 0, deltaY, ctrlKey: true, clientX: 600, clientY: 400});
      pinch(Math.log(1 / 0.8) / 0.008); await wait(20); same('pinched to 0.8');
      pinch(-Math.log(1 / 0.8) / 0.008); await wait(20); same('pinched back');
      if (SECTION === 'c1/s1') {
        pinch(Math.log(1 / 0.6) / 0.008); await wait(20);
        assert(tile(SECTION).getAttribute('class').includes('pm-open'), name + ' pinched to 0.6 stays open');
        assert.strictEqual(arrows(SECTION).length, 0, 'pinched to 0.6, no arrows');
        pinch(-Math.log(1 / 0.6) / 0.008); await wait(20); same('pinched back from 0.6');
      }
      const across = SECTION === 'c0/s1' ? [200, 0] : [0, 200];
      emit(canvas, 'wheel', {deltaX: across[0], deltaY: across[1]}); await wait(20);
      assert.strictEqual(arrows(SECTION).length, 0, 'scrolled 200 px across, no arrows');
      assert.notStrictEqual(title(), name, 'scrolled 200 px across, the pane leaves ' + name);
      emit(canvas, 'wheel', {deltaX: -across[0], deltaY: -across[1]}); await wait(20); same('scrolled back');
      emit(button('Zoom out'), 'click'); await wait(20);
      assert.strictEqual(arrows(SECTION).length, 0, 'a step further out, no arrows');
      assert.notStrictEqual(title(), name, 'a step further out, the pane leaves ' + name);
      emit(button('Zoom in'), 'click'); await wait(20); same('a step back in');
      emit(document, 'keydown', {key: 'Escape'}); await wait(40);
      assert.strictEqual(title(), SECTION.replace(/^c(\d+)\/.*$/, 'Chapter $1'), 'Escape goes up to its chapter');
      assert.strictEqual(arrows(SECTION).length, 0, 'up a level, no arrows');
    """, _short_and_narrow(tmp_path / "short"), hash="#part=" + section.split("/")[0])


def test_a_part_opened_over_a_child_that_fills_the_view_keeps_it_until_the_camera_comes_closer(tmp_path: Path) -> None:
    """Chapter 2, opened by a second click, shows Section 2.0 over most of the stage. Scrolled, the chapter keeps the view,
    its arrows and the reading pane, and so it does when the stage narrows to 860 px with the camera left as it was; a
    zoom step in, closer than its opening, hands the view to Section 2.0."""
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(30);
      const keys = list => list.map(a => a.key).sort(), title = () => $('.pm-reader').querySelector('h2').textContent;
      const canvas = $('.pm-stage').querySelector('svg');
      await tap('c2'); await tap('c2');
      const b = box('c2/s0'), drawn = keys(arrows('c2'));
      assert(b.x <= 600 && b.x + b.w >= 600 && b.y <= 400 && b.y + b.h >= 400 &&
        Math.min(b.w, 1200) * Math.min(b.h, 800) >= 0.45 * 1200 * 800, 'Section 2.0 fills the view: ' + JSON.stringify(b));
      assert(drawn.length > 0 && title() === 'Chapter 2', 'Chapter 2 opened has arrows: ' + drawn + ', ' + title());
      for (const dy of [1, 20, -21]) {
        emit(canvas, 'wheel', {deltaX: 0, deltaY: dy}); await wait(20);
        assert.deepStrictEqual(keys(arrows('c2')), drawn, 'scrolled ' + dy + ', the same arrows');
        assert.strictEqual(title(), 'Chapter 2', 'scrolled ' + dy + ', the pane');
      }
      window.Element.prototype.getBoundingClientRect = () => new window.DOMRect(0, 0, 860, 800);
      window.resizeNow(); await wait(30);
      assert.deepStrictEqual(keys(arrows('c2')), drawn, 'the stage narrowed, the same arrows');
      assert.strictEqual(title(), 'Chapter 2', 'the stage narrowed, the pane');
      emit($$('button').find(node => node.getAttribute('aria-label') === 'Zoom in'), 'click'); await wait(20);
      assert.strictEqual(title(), 'Section 2.0', 'a step in, Section 2.0 takes the view');
      assert.strictEqual(arrows('c2').length, 0, 'a step in, no arrows of Chapter 2');
    """, _short_and_narrow(tmp_path / "linked", linked=True), hash="#part=c2",
        before="window.ResizeObserver = class { constructor(run) { window.resizeNow = run; } observe() {} };")


def _crowded(path: Path, first: bool = False) -> tuple[Path, str, str]:
    """Chapter 0: "Crowded", a section of 30 subsections of one result, and "Big", a section of 400, Crowded first or
    second; Chapter 1: sections of 50 and 3 results. Big and Crowded use each other's results, and both use Section 1.1.
    Returns the map and the ids of Crowded and Big."""
    crowd, big = ("c0/s0", "c0/s1") if first else ("c0/s1", "c0/s0")
    records: list[dict[str, object]] = [{"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False}]
    def scope(pid: str, title: str, parent: str, results: int) -> None:
        records.append({"id": pid, "kind": "scope", "title": title, "parent": parent, "result": False})
        records.extend({"id": f"{pid}/r{i}", "kind": "node", "title": f"{title}, result {i}", "parent": pid, "result": True,
                        "status": "planned"} for i in range(results))
    scope("c0", "Chapter 0", "roadmap", 0)
    for pid in sorted([crowd, big]):
        scope(pid, "Crowded" if pid == crowd else "Big", "c0", 0 if pid == crowd else 400)
    for pid, title, parent, results in [("c1", "Chapter 1", "roadmap", 0), ("c1/s0", "Section 1.0", "c1", 50),
                                        ("c1/s1", "Section 1.1", "c1", 3)]:
        scope(pid, title, parent, results)
    for k in range(30):
        scope(f"{crowd}/t{k}", f"Subsection {k}", crowd, 1)
    relations = [(f"{big}/r0", f"{crowd}/t0/r0", 1, 0), (f"{crowd}/t1/r0", "c1/s1/r0", 1, 0),
                 ("c1/s0/r1", f"{big}/r1", 1, 0), (f"{big}/r2", "c1/s1/r1", 1, 0)]
    project_map.write_project_map(path, project_map.build_project_map(records, relations))
    return path, crowd, big


@pytest.mark.parametrize("first", [False, True], ids=["after-the-big-section", "before-it"])
def test_a_part_opened_to_the_stages_top_left_keeps_its_arrows_as_the_reader_moves_inside_it(tmp_path: Path, first: bool) -> None:
    """Crowded's subsections, too small to name at the fit, make its opening come closer, with the section at the stage's
    top left, clear of the stage's centre, where Big lies. Scrolled, it keeps its arrows and the reading pane, whichever
    section comes first, and so it does when the stage shrinks to 700 x 600 with the camera left as it was."""
    path, crowd, big = _crowded(tmp_path / "crowded", first)
    _walk(tmp_path, _PICKED_ARROWS + f"const CROWD = {json.dumps(crowd)}, BIG = {json.dumps(big)};\n" + r"""
      await wait(30);
      const keys = list => list.map(a => a.key).sort(), title = () => $('.pm-reader').querySelector('h2').textContent;
      await tap(CROWD); await tap(CROWD);
      const b = box(CROWD), drawn = keys(arrows(CROWD)), c = box(BIG);
      assert(b.x + b.w < 600 && b.x < 0, 'the crowded section opens at the top left, clear of the centre: ' + JSON.stringify(b));
      assert(c.x <= 600 && c.x + c.w >= 600 && c.y <= 400 && c.y + c.h >= 400, 'the big section lies under the centre');
      assert.deepStrictEqual(drawn, ['link:used-by:' + BIG, 'link:uses:c1/s1']);
      for (const [dx, dy] of [[0, 1], [0, 20], [20, 0], [-20, -21]]) {
        emit($('.pm-stage').querySelector('svg'), 'wheel', {deltaX: dx, deltaY: dy}); await wait(20);
        assert.deepStrictEqual(keys(arrows(CROWD)), drawn, 'scrolled ' + [dx, dy] + ', the same arrows');
        assert.strictEqual(title(), 'Crowded', 'scrolled ' + [dx, dy] + ', the pane');
      }
      window.Element.prototype.getBoundingClientRect = () => new window.DOMRect(0, 0, 700, 600);
      window.resizeNow(); await wait(30);
      emit($('.pm-stage').querySelector('svg'), 'wheel', {deltaX: 0, deltaY: 1}); await wait(20);
      assert.deepStrictEqual(keys(arrows(CROWD)), drawn, 'the stage shrank, the same arrows');
      assert.strictEqual(title(), 'Crowded', 'the stage shrank, the pane');
    """, path, hash="#part=c0", before="window.ResizeObserver = class { constructor(run) { window.resizeNow = run; } observe() {} };")


def test_a_part_whose_opening_leaves_it_closed_keeps_its_arrows_as_the_reader_moves_inside_it(tmp_path: Path) -> None:
    """On a 600 x 900 stage, Crowded's opening comes as close as it may, twice the fit, and still leaves its subsections
    too small to name, so it is drawn closed. Scrolled, it keeps its arrows and the reading pane."""
    path, crowd, big = _crowded(tmp_path / "crowded")
    _walk(tmp_path, _PICKED_ARROWS + f"const CROWD = {json.dumps(crowd)};\n" + r"""
      await wait(30);
      const keys = list => list.map(a => a.key).sort(), title = () => $('.pm-reader').querySelector('h2').textContent;
      await tap(CROWD); await tap(CROWD);
      const drawn = keys(arrows(CROWD));
      assert.strictEqual(decodeURIComponent(location.hash), '#part=' + CROWD);
      assert(!tile(CROWD).getAttribute('class').includes('pm-open'), 'Crowded opened is drawn closed');
      assert(drawn.length > 0, 'Crowded opened has arrows');
      for (const [dx, dy] of [[0, 1], [0, 20], [0, -21]]) {
        emit($('.pm-stage').querySelector('svg'), 'wheel', {deltaX: dx, deltaY: dy}); await wait(20);
        assert.deepStrictEqual(keys(arrows(CROWD)), drawn, 'scrolled ' + [dx, dy] + ', the same arrows');
        assert.strictEqual(title(), 'Crowded', 'scrolled ' + [dx, dy] + ', the pane');
      }
    """, path, hash="#part=c0", before="window.Element.prototype.getBoundingClientRect = () => new window.DOMRect(0, 0, 600, 900);")


@pytest.mark.parametrize("way", ["turned", "moved", "back"], ids=["on-a-turned-stage", "moved-then-turned", "reached-by-back"])
def test_a_short_part_keeps_its_arrows_after_its_cards_local_graph_closes(tmp_path: Path, way: str) -> None:
    """Section 1.1, wide and short, opened by a second click, then one of its cards' local graph: either the stage turns
    to 400 x 700 while the graph is open, so Escape frames the section again for it, the reader having scrolled it or
    not, or the reader opens Section 1.0 instead and comes back to the graph with Back twice. Escape brings the section
    back with its arrow, which a 1 px scroll keeps, with the reading pane."""
    _walk(tmp_path, _PICKED_ARROWS + f"const WAY = {json.dumps(way)};\n" + r"""
      await wait(30);
      const keys = list => list.map(a => a.key).sort(), title = () => $('.pm-reader').querySelector('h2').textContent;
      const canvas = $('.pm-stage').querySelector('svg');
      await tap('c1/s1'); await tap('c1/s1');
      const drawn = keys(arrows('c1/s1'));
      assert(drawn.length > 0, 'Section 1.1 opened has its arrow');
      if (WAY === 'moved') { emit(canvas, 'wheel', {deltaX: 0, deltaY: 1}); await wait(20); }
      await press($('.pm-result[data-result="c1/s1/r0"]').querySelector('rect')); await wait(60);
      assert(!$('.pm-local').hidden, 'the card opens its local graph');
      if (WAY !== 'back') {
        window.Element.prototype.getBoundingClientRect = () => new window.DOMRect(0, 0, 400, 700);
        window.resizeNow(); await wait(30);
      } else {
        emit(document, 'keydown', {key: 'Escape'}); await wait(60);
        await tap('c1/s0'); await tap('c1/s0');
        assert.strictEqual(title(), 'Section 1.0', 'Section 1.0 opened');
        history.back(); await wait(60); history.back(); await wait(60);
        assert(!$('.pm-local').hidden, 'Back twice reaches the local graph');
      }
      emit(document, 'keydown', {key: 'Escape'}); await wait(60);
      assert.deepStrictEqual(keys(arrows('c1/s1')), drawn, 'back from the local graph, the same arrow');
      emit(canvas, 'wheel', {deltaX: 0, deltaY: 1}); await wait(20);
      assert.deepStrictEqual(keys(arrows('c1/s1')), drawn, 'scrolled 1 px, the same arrow');
      assert.strictEqual(title(), 'Section 1.1', 'scrolled 1 px, the pane');
    """, _short_and_narrow(tmp_path / "short"), hash="#part=c1", before="window.ResizeObserver = class { constructor(run) { window.resizeNow = run; } observe() {} };")


def test_escape_from_a_local_graph_on_a_turned_stage_goes_back_to_the_part_the_view_was_in(tmp_path: Path) -> None:
    """Section 1.1 opened by a second click, then scrolled away until Section 1.0 is the part the view is in; one of
    Section 1.0's cards opens its local graph, and the stage turns to 400 x 700. Escape frames Section 1.0, not the
    opened section the reader had left."""
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(30);
      const title = () => $('.pm-reader').querySelector('h2').textContent, canvas = $('.pm-stage').querySelector('svg');
      await tap('c1/s1'); await tap('c1/s1');
      for (let step = 0; step < 8; step++) { emit(canvas, 'wheel', {deltaX: 0, deltaY: 50}); await wait(20); }
      assert.strictEqual(title(), 'Section 1.0', 'scrolled away, the view is in Section 1.0');
      await press($('.pm-result[data-result="c1/s0/r0"]').querySelector('rect')); await wait(60);
      assert(!$('.pm-local').hidden, 'the card opens its local graph');
      window.Element.prototype.getBoundingClientRect = () => new window.DOMRect(0, 0, 400, 700);
      window.resizeNow(); await wait(30);
      emit(document, 'keydown', {key: 'Escape'}); await wait(60);
      const b = box('c1/s0');
      assert(b.x <= 200 && b.x + b.w >= 200 && b.y <= 350 && b.y + b.h >= 350, 'back from the local graph, Section 1.0 is framed: ' + JSON.stringify(b));
      assert.notStrictEqual(title(), 'Section 1.1', 'the section left behind is not the pane');
      assert.strictEqual(arrows('c1/s1').length, 0, 'no arrows of the section left behind');
    """, _short_and_narrow(tmp_path / "short"), hash="#part=c1",
        before="window.ResizeObserver = class { constructor(run) { window.resizeNow = run; } observe() {} };")


def test_a_part_opened_by_a_second_click_has_its_arrows_back_when_a_cards_local_graph_closes(tmp_path: Path) -> None:
    """Opened by a second click, Section 0.0 has its arrows. A click on one of its cards opens that result's local graph
    in place of the map, and Escape brings the map back as it was, the arrows too, also when a second card was pressed
    while the first one's graph loaded."""
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(30);
      const keys = list => list.map(a => a.key).sort();
      await tap('c0/s0'); await tap('c0/s0');
      const opened = keys(arrows('c0/s0'));
      assert(opened.length > 0, 'opened, Section 0.0 has arrows');
      await press($('.pm-result[data-result="c0/s0/r0"]').querySelector('rect')); await wait(60);
      assert(!$('.pm-local').hidden, 'the card opens its local graph');
      emit(document, 'keydown', {key: 'Escape'}); await wait(60);
      assert($('.pm-local').hidden, 'Escape closes it');
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Section 0.0');
      assert.deepStrictEqual(keys(arrows('c0/s0')), opened, 'back from the local graph, the same arrows');
      // Two cards pressed at once: the second opens its graph while the first one's still loads.
      for (const id of ['c0/s0/r1', 'c0/s0/r2']) {
        const rect = $('.pm-result[data-result="' + id + '"]').querySelector('rect');
        emit(rect, 'pointerdown', {button: 0, pointerId: 1}); emit(rect, 'pointerup', {button: 0, pointerId: 1});
      }
      await wait(60);
      assert(!$('.pm-local').hidden, 'the second card opens its local graph');
      emit(document, 'keydown', {key: 'Escape'}); await wait(60);
      assert.deepStrictEqual(keys(arrows('c0/s0')), opened, 'back from the second graph, the same arrows');
    """, _hidden_sections(tmp_path / "hidden", 28))


@pytest.mark.parametrize("height", [800, 300])
def test_an_opened_parts_arrows_to_parts_beyond_the_room_run_straight_to_its_edge(tmp_path: Path, height: int) -> None:
    """Chapter 1's last section holds two sections; the first uses Section 0.0, which uses it back, and Section 2.1
    uses it. Opened by a second click, it fills the stage, and Section 0.0 lies beyond the room the map draws in, 2000 px
    around the stage: its two arrows run straight along one bearing, cut at that room's edge, as two lines 6 px apart.
    That holds on a short stage too, where they leave the opened part's top at a slant. The arrow to Section 2.1 leaves
    84 px above the stage's foot, clear of the hint and the zoom tools, or on the short stage, where Section 2.1 lies
    above, 84 px below the top, clear of the title pinned there."""
    path, sub = tmp_path / "far", "c1/s18/s0"
    relations = [(f"{sub}/r0", "c0/s0/r0", 1, 0), ("c0/s0/r1", f"{sub}/r1", 1, 0), ("c2/s1/r0", f"{sub}/r2", 1, 0)]
    project_map.write_project_map(path, project_map.build_project_map(_sectioned(((80, 80), (1,) * 18 + ((20, 5),), (80, 80))), relations))
    _walk(tmp_path, _PICKED_ARROWS + f"const SUB = {json.dumps(sub)}, H = {height};\n" + r"""
      await wait(40);
      await tap(SUB); await tap(SUB); await wait(40);
      assert.strictEqual(decodeURIComponent(location.hash), '#part=' + SUB);
      const drawn = arrows(SUB), arrow = key => drawn.find(a => a.key === key), homeEnd = a => a.from === SUB ? a.start : a.end;
      assert.deepStrictEqual(drawn.map(a => a.key).sort(), ['link:used-by:c0/s0', 'link:used-by:c2/s1', 'link:uses:c0/s0']);
      const there = arrow('link:uses:c0/s0'), back = arrow('link:used-by:c0/s0');
      for (const a of [there, back]) {
        assert([0, 1].every(k => Math.abs(2 * a.control[k] - a.start[k] - a.end[k]) <= 0.2), a.key + ' runs straight: ' + a.d);
        const far = a.from === SUB ? a.end : a.start;
        assert([far[0] + 2000, far[1] + 2000, far[0] - 3200, far[1] - H - 2000].some(d => Math.abs(d) <= 0.1),
          a.key + ' is cut at the edge of the room: ' + a.d);
      }
      const bearing = a => Math.atan2(a.end[1] - a.start[1], a.end[0] - a.start[0]);
      assert(Math.abs(Math.abs(bearing(there) - bearing(back)) - Math.PI) <= 0.01, there.d + ' and ' + back.d + ' keep one bearing');
      // How far the second line lies from the first, square to them.
      const run = [0, 1].map(k => (there.end[k] - there.start[k]) / length(there.start, there.end));
      const spacing = Math.abs(turn([0, 0], run, [0, 1].map(k => back.start[k] - there.start[k])));
      assert(Math.abs(spacing - 6) <= 0.3, there.d + ' and ' + back.d + ' lie ' + spacing.toFixed(2) + ' px apart');
      // Section 2.1 lies below on the tall stage, and its arrow leaves 84 px above the foot; on the short stage it lies
      // above, and its arrow leaves 84 px below the top, clear of the title pinned there.
      const down = arrow('link:used-by:c2/s1');
      assert(Math.abs(homeEnd(down)[1] - {800: 716, 300: 84}[H]) <= 0.1, down.key + ' leaves inside the margins: ' + down.d);
    """, path, hash="#part=c1%2Fs18",
          before=f"window.Element.prototype.getBoundingClientRect = () => new window.DOMRect(0, 0, 1200, {height});")


def test_a_picked_part_partly_off_the_stage_keeps_its_arrows_ends_on_the_stage(tmp_path: Path) -> None:
    """In the overview Section 0.0 lies right of Section 0.1, which it uses, and below Section 2.1, which it uses too.
    Picked and swiped a pixel at a time until its left side leaves the stage, Section 0.0 has its arrows' ends move on
    with that side and then stay on the stage, none more than 2 px a step. With a side 40 px or more off the stage, the
    end there keeps 40 px inside: the arrow from Section 0.1 ends 40 px inside the stage's left edge. Swiped on until a
    sliver of it shows, its ends still move no more than twice the step. Section 0.1, picked and swiped the other way
    across the right edge, the same: its arrow to Section 0.0 starts 40 px inside that edge. Section 2.1, picked and
    swiped a pixel at a time across the foot, the same, and with its foot 84 px or more off the stage its arrow to
    Section 0.0 starts 84 px above the stage's foot, clear of the hint and the zoom tools. Section 0.0, picked again,
    zoomed in and panned until its top lies 100 px off the stage, has its arrow from Section 2.1 end 84 px below the
    top, clear of where a title pins."""
    _walk(tmp_path, _PICKED_ARROWS + r"""
      await wait(30);
      const canvas = $('.pm-stage').querySelector('svg');
      // A swipe moves the map dx px left and dy px up.
      const swipe = async (dx, dy = 0) => { emit(canvas, 'wheel', {deltaX: dx, deltaY: dy}); await wait(20); };
      const arrow = (home, key) => arrows(home).find(a => a.key === key);
      const ends = home => new Map(arrows(home).map(a => [a.key, a.from === home ? a.start : a.end]));
      // The most any end of a part's arrows moves in one step of a swipe.
      const steady = async (home, steps, dx, dy = 0) => {
        let last = ends(home), worst = 0;
        for (let step = 0; step < steps; step++) {
          await swipe(dx, dy);
          const now = ends(home);
          assert.deepStrictEqual([...now.keys()], [...last.keys()], 'the same arrows as the step before');
          for (const [key, point] of now) worst = Math.max(worst, length(point, last.get(key)));
          last = now;
        }
        return worst;
      };
      const rest = box('c0/s0'), restLeft = box('c0/s1'), restUp = box('c2/s1');
      await tap('c0/s0');
      await swipe(box('c0/s0').x - 4);
      const crossing = await steady('c0/s0', 10, 1);
      assert(Math.abs(box('c0/s0').x + 6) <= 0.5, 'its left side lies 6 px off the stage: ' + JSON.stringify(box('c0/s0')));
      assert(crossing <= 2, 'an end moved ' + crossing.toFixed(1) + ' px in a 1 px step');
      assert([...ends('c0/s0').values()].every(([x, y]) => x >= 0 && x <= 1200 && y >= 0 && y <= 800), 'its ends lie on the stage');
      await swipe(60);
      const into = arrow('c0/s0', 'link:uses:c0/s1');
      assert(into && Math.abs(into.end[0] - 40) <= 0.1, 'the arrow from Section 0.1 ends 40 px inside the left edge: ' + (into && into.d));
      await swipe(box('c0/s0').x + box('c0/s0').w - 60);
      const leaving = await steady('c0/s0', 13, 4);
      assert(Math.abs(box('c0/s0').x + box('c0/s0').w - 8) <= 0.5, 'a sliver of it shows: ' + JSON.stringify(box('c0/s0')));
      assert(leaving <= 8, 'an end moved ' + leaving.toFixed(1) + ' px in a 4 px step');
      await swipe(box('c0/s0').x - rest.x);
      await tap('c0/s1');
      await swipe(box('c0/s1').x + box('c0/s1').w - 1196);
      const crossingRight = await steady('c0/s1', 10, -1);
      assert(Math.abs(box('c0/s1').x + box('c0/s1').w - 1206) <= 0.5, 'its right side lies 6 px off the stage: ' + JSON.stringify(box('c0/s1')));
      assert(crossingRight <= 2, 'an end moved ' + crossingRight.toFixed(1) + ' px in a 1 px step');
      await swipe(-60);
      const out = arrow('c0/s1', 'link:used-by:c0/s0');
      assert(out && Math.abs(out.start[0] - 1160) <= 0.1, 'the arrow to Section 0.0 starts 40 px inside the right edge: ' + (out && out.d));
      await swipe(box('c0/s1').x - 1140);
      const leavingRight = await steady('c0/s1', 13, -4);
      assert(Math.abs(box('c0/s1').x - 1192) <= 0.5, 'a sliver of it shows: ' + JSON.stringify(box('c0/s1')));
      assert(leavingRight <= 8, 'an end moved ' + leavingRight.toFixed(1) + ' px in a 4 px step');
      await swipe(box('c0/s1').x - restLeft.x);
      await tap('c2/s1');
      await swipe(0, box('c2/s1').y + box('c2/s1').h - 796);
      const crossingFoot = await steady('c2/s1', 10, 0, -1);
      assert(Math.abs(box('c2/s1').y + box('c2/s1').h - 806) <= 0.5, 'its foot lies 6 px off the stage: ' + JSON.stringify(box('c2/s1')));
      assert(crossingFoot <= 2, 'an end moved ' + crossingFoot.toFixed(1) + ' px in a 1 px step');
      await swipe(0, box('c2/s1').y + box('c2/s1').h - 900);
      const foot = arrow('c2/s1', 'link:used-by:c0/s0');
      assert(foot && Math.abs(foot.start[1] - 716) <= 0.1, 'the arrow to Section 0.0 starts 84 px above the foot: ' + (foot && foot.d));
      // Zoomed in, so that more than twice the top margin of Section 0.0 shows, and panned until its top lies 100 px off.
      await swipe(0, box('c2/s1').y - restUp.y);
      await tap('c0/s0');
      emit($$('button').find(button => button.getAttribute('aria-label') === 'Zoom in'), 'click'); await wait(20);
      await swipe(0, box('c0/s0').y + 100);
      assert(box('c0/s0').y + box('c0/s0').h > 168, 'more than twice the margin of it shows: ' + JSON.stringify(box('c0/s0')));
      const down = arrow('c0/s0', 'link:uses:c2/s1');
      assert(down && Math.abs(down.end[1] - 84) <= 0.1, 'the arrow from Section 2.1 ends 84 px below the top: ' + (down && down.d));
    """, _hidden_sections(tmp_path / "hidden", 28))


def test_a_picked_parts_arrow_to_a_part_crossing_the_rooms_edge_moves_with_the_camera(tmp_path: Path) -> None:
    """Chapter 1's last section holds two sections; the first uses Section 0.0, which lies beyond the room the map
    draws in, 2000 px around the stage. Picked, the first has a straight arrow from Section 0.0, cut at the room's edge.
    Swiped 4 px at a time until Section 0.0 comes into the room, the arrow only bows in gradually: in no step does it
    move on the stage more than 2 px beyond the swipe."""
    path, sub = tmp_path / "far", "c1/s18/s0"
    relations = [(f"{sub}/r0", "c0/s0/r0", 1, 0), ("c0/s0/r1", f"{sub}/r1", 1, 0), ("c2/s1/r0", f"{sub}/r2", 1, 0)]
    project_map.write_project_map(path, project_map.build_project_map(_sectioned(((80, 80), (1,) * 18 + ((20, 5),), (80, 80))), relations))
    _walk(tmp_path, _PICKED_ARROWS + f"const SUB = {json.dumps(sub)};\n" + r"""
      await wait(40);
      await tap(SUB); await wait(40);
      const canvas = $('.pm-stage').querySelector('svg');
      const swipe = async dx => { emit(canvas, 'wheel', {deltaX: dx, deltaY: 0}); await wait(20); };
      const arrow = () => arrows(SUB).find(a => a.key === 'link:uses:c0/s0');
      const at = (a, t) => [0, 1].map(k => (1 - t) * (1 - t) * a.start[k] + 2 * (1 - t) * t * a.control[k] + t * t * a.end[k]);
      const points = a => Array.from({length: 1001}, (_, i) => at(a, i / 1000));
      const onStage = ([x, y]) => x >= 0 && x <= 1200 && y >= 0 && y <= 800;
      const toSegment = (p, a, b) => {
        const d = [b[0] - a[0], b[1] - a[1]], t = Math.max(0, Math.min(1, ((p[0] - a[0]) * d[0] + (p[1] - a[1]) * d[1]) / (d[0] * d[0] + d[1] * d[1] || 1)));
        return Math.hypot(p[0] - a[0] - t * d[0], p[1] - a[1] - t * d[1]);
      };
      // How far this frame's points on the stage lie from the last frame's line, moved 4 px right with the map.
      const moved = (now, then) => Math.max(0, ...now.filter(onStage).map(p => {
        let best = Infinity;
        for (let i = 1; i < then.length; i++) best = Math.min(best, toSegment(p, [then[i - 1][0] + 4, then[i - 1][1]], [then[i][0] + 4, then[i][1]]));
        return best;
      }));
      const cut = a => Math.abs(a.start[0] + 2000) <= 0.1;
      await swipe(-1800);
      assert(cut(arrow()), 'Section 0.0 lies beyond the room: ' + arrow().d);
      let then = points(arrow()), worst = 0;
      for (let step = 0; step < 40; step++) {
        await swipe(-4);
        const now = points(arrow());
        worst = Math.max(worst, moved(now, then));
        then = now;
      }
      assert(!cut(arrow()), 'Section 0.0 came into the room: ' + arrow().d);
      assert(worst <= 2, 'the arrow moved ' + worst.toFixed(1) + ' px beyond the swipe in one step');
    """, path, hash="#part=c1%2Fs18")


def test_with_motion_a_part_opened_keeps_its_arrows_though_the_reader_nudges_the_map_in_flight(tmp_path: Path) -> None:
    """With motion, a second click flies inside Section 0.0. An arrow key pressed early in the flight lets go of the
    reading pane's pin while the whole project is still the view, and the arrows hide; the flight goes on, and once it
    lands inside Section 0.0, with the reading pane on it, its arrows show."""
    _walk(tmp_path, _PICKED_ARROWS + r"""
      const land = async () => { window.clock += 1000; await wait(); };
      await wait(30); await land();
      await tap('c0/s0'); await land();
      await tap('c0/s0');
      window.clock += 60; await wait(1);
      emit($('.pm-stage').querySelector('svg'), 'keydown', {key: 'ArrowLeft'}); await wait(1);
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Library', 'in flight, the reading pane is on the whole project');
      assert.strictEqual(arrows('c0/s0').length, 0, 'in flight, no arrows');
      window.clock += 60; await wait(1);
      await land();
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Section 0.0');
      assert(arrows('c0/s0').length > 0, 'landed inside Section 0.0, its arrows show');
    """, _hidden_sections(tmp_path / "hidden", 28), before=_MOTION)


def _groups(tmp_path: Path, *, exercises: int = 10, prefix: str = "e") -> Path:
    """A chapter that builds up to Lagrange's theorem through cosets and the index, used by Cauchy, Sylow and Abel
    summation; ten exercises use groups, so groups is a hub. ``exercises`` and ``prefix`` make another build."""
    groups = tmp_path / "groups"
    records: list[dict[str, object]] = [
        {"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False},
        {"id": "Algebra", "kind": "scope", "title": "Algebra", "parent": "roadmap", "result": False},
        {"id": "Algebra/groups", "kind": "scope", "title": "Groups", "parent": "Algebra", "result": False},
        {"id": "Algebra/exercises", "kind": "scope", "title": "Exercises", "parent": "Algebra", "result": False},
        {"id": "Analysis", "kind": "scope", "title": "Analysis", "parent": "roadmap", "result": False},
    ]
    chapter = [("group", "Group", "fully_proved"), ("subgroup", "Subgroup", "fully_proved"), ("coset", "Coset", "proved"),
               ("index", "Index", "stated"), ("lagrange", "Lagrange's theorem", "can_prove"), ("cauchy", "Cauchy's theorem", "planned"),
               ("sylow", "Sylow's theorems", "planned")]
    records += [{"id": f"Algebra/groups/{name}", "kind": "node", "title": title, "parent": "Algebra/groups", "result": True,
                 "status": status, "route": f"../roadmap/Algebra/groups/index.html#{name}"} for name, title, status in chapter]
    records += [{"id": f"Algebra/exercises/{prefix}{k}", "kind": "node", "title": f"Exercise {k}",
                 "parent": "Algebra/exercises", "result": True, "status": "planned"} for k in range(exercises)]
    records.append({"id": "Analysis/abel", "kind": "node", "title": "Abel summation", "parent": "Analysis", "result": True, "status": "planned"})
    g = "Algebra/groups/"
    relations = [(g + "subgroup", g + "group", 1, 0), (g + "coset", g + "subgroup", 1, 0), (g + "index", g + "coset", 1, 0),
                 (g + "lagrange", g + "index", 1, 0), (g + "lagrange", g + "subgroup", 1, 0), (g + "cauchy", g + "lagrange", 0, 1),
                 (g + "sylow", g + "cauchy", 1, 0), (g + "sylow", g + "lagrange", 1, 0), ("Analysis/abel", g + "lagrange", 1, 0)]
    relations += [(f"Algebra/exercises/{prefix}{k}", g + "group", 1, 0) for k in range(exercises)]
    project_map.write_project_map(groups, project_map.build_project_map(records, relations))
    return groups


_TO_LAGRANGE = r"""
  (await open("Lagrange")).blur();
  const card = id => $(`.pm-result[data-result="Algebra/groups/${id}"]`);
  const click = async id => {
    const rect = card(id).querySelector('rect');
    await press(rect);
  };
  const panel = $('.pm-local'), level = () => panel.querySelector('[aria-pressed="true"]').textContent;
  const drawn = () => $$('.pm-result').map(node => node.getAttribute('data-result').split('/').pop()).sort();
  const where = id => ['x', 'y', 'width'].map(name => card(id).querySelector('rect').getAttribute(name)).join();
"""


def test_a_click_on_a_result_opens_its_local_graph_and_escape_and_back_restore_the_map(tmp_path: Path) -> None:
    _walk(tmp_path, _TO_LAGRANGE + r"""
      assert(panel.hidden && $$('.pm-part').length > 0);
      const before = where('lagrange'), entries = history.length;
      await click('lagrange');
      // Level 1: the index and the coset it rests on, and the subgroup it uses directly; the map's parts make way, at
      // once with reduced motion. What it feeds into is drawn too, and the reading pane shows the result as a click
      // shows it.
      assert(!panel.hidden && $$('.pm-part').length === 0);
      assert.deepStrictEqual([$('.pm-ghost').children.length, $('.pm-flying').children.length], [0, 0]);
      assert.strictEqual(panel.querySelector('.pm-local-title strong').textContent, "Lagrange's theorem");
      assert.strictEqual(level(), '1');
      assert.deepStrictEqual(drawn(), ['abel', 'cauchy', 'coset', 'index', 'lagrange', 'subgroup', 'sylow']);
      // Groups, four steps back, is not shown at level 1.
      assert.strictEqual(panel.querySelector('.pm-local-count').textContent, '3 / 4');
      assert.strictEqual(panel.querySelector('.pm-local-count').title, 'Showing 3 of 4 results it builds on');
      assert.strictEqual(panel.querySelector('.pm-local-extra').hidden, true);
      assert.strictEqual(panel.querySelector('.pm-local-details').getAttribute('aria-expanded'), 'false');
      assert(card('lagrange').getAttribute('class').includes('pm-selected'));
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, "Lagrange's theorem");
      assert.strictEqual(history.length, entries + 1);
      // Cauchy's theorem uses it only in its proof. Its link to Subgroup, which the index already reaches, is one the
      // map leaves out.
      const routes = $$('.pm-card-route').map(path => path.querySelector('title').textContent);
      assert(routes.includes("Cauchy's theorem uses Lagrange's theorem in its proof") &&
        routes.includes("Lagrange's theorem uses Subgroup; other links imply it, so the map leaves it out"), routes.join('; '));
      // Level 3 shows the whole ancestry; groups, used by eleven results, is a chip that opens its own graph.
      emit($$('button', panel).find(b => b.textContent === '3'), 'click'); await wait(10);
      assert.strictEqual(level(), '3');
      assert(!drawn().includes('group'), 'a hub is never a card');
      const chip = panel.querySelector('.pm-hub');
      assert.strictEqual(chip.textContent, 'Group');
      assert.strictEqual(panel.querySelector('.pm-local-count').textContent, '4 / 4');
      assert.strictEqual(history.length, entries + 1, 'a level is not a new place');
      // A click on a card inside moves the focus there, at the same level, and Back returns. Index's level 3 draws
      // nothing more than its level 2, which lists Group already, so level 2 is pressed.
      await click('index');
      assert.strictEqual(panel.querySelector('.pm-local-title strong').textContent, 'Index');
      assert.strictEqual(level(), '2');
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Index');
      history.back(); await wait(40);
      assert.strictEqual(panel.querySelector('.pm-local-title strong').textContent, "Lagrange's theorem");
      // Escape goes back to the map as it was: the same camera, and Lagrange's theorem still selected from the search.
      emit(app, 'keydown', {key: 'Escape'}); await wait(30);
      assert(panel.hidden && $$('.pm-part').length > 0);
      assert.strictEqual(where('lagrange'), before);
      assert(card('lagrange').getAttribute('class').includes('pm-selected'));
      // Back reopens the graph, and once more returns to the search's arrival.
      history.back(); await wait(40);
      assert(!panel.hidden && level() === '3');
      history.back(); await wait(40);
      assert(panel.hidden && where('lagrange') === before);
      // The chip opens the hub's own graph.
      await click('lagrange');
      emit($$('button', panel).find(b => b.textContent === '3'), 'click'); await wait(10);
      emit(panel.querySelector('.pm-hub'), 'click'); await wait(40);
      assert.strictEqual(panel.querySelector('.pm-local-title strong').textContent, 'Group');
      assert.strictEqual(panel.querySelector('.pm-local-count').textContent, 'It builds on no other result.');
      assert.strictEqual(panel.querySelector('.pm-local-count').title, 'It builds on no other result.');
      // Eleven results use it: the eight most used are drawn, and the rest are counted under them.
      assert($$('text').some(text => text.textContent === '+3 more'));
    """, _groups(tmp_path))


_HORN = [("is-horn", "Horn formula"), ("body-in", "Body of a clause contained in a set"), ("derive", "Forward-chaining step"),
         ("close", "Forward-chaining closure"), ("least-model", "Least model candidate"),
         ("least-model-le", "On Horn formulas, the least model candidate lies below every model"),
         ("satisfies-least-model-iff", "Horn satisfiability via the least model"), ("horn-sat", "Horn satisfiability test"),
         ("horn-sat-eq-true-iff", "Correctness of the Horn satisfiability test")]


def _horn(tmp_path: Path) -> Path:
    """ATLAS's Horn satisfiability folder: its nine results and nineteen links, and Horn formula's use of a result in
    the folder beside it."""
    horn = tmp_path / "horn"
    records: list[dict[str, object]] = [
        {"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False},
        {"id": "Logic", "kind": "scope", "title": "Logic", "parent": "roadmap", "result": False},
        {"id": "Logic/horn", "kind": "scope", "title": "Horn satisfiability", "parent": "Logic", "result": False},
        {"id": "Logic/cnf", "kind": "scope", "title": "Conjunctive normal form", "parent": "Logic", "result": False},
        {"id": "Logic/cnf/cnf", "kind": "node", "title": "CNF formula", "parent": "Logic/cnf", "result": True, "status": "fully_proved"},
    ]
    records += [{"id": f"Logic/horn/{name}", "kind": "node", "title": title, "parent": "Logic/horn", "result": True,
                 "status": "fully_proved"} for name, title in _HORN]
    s, t, le = "satisfies-least-model-iff", "horn-sat-eq-true-iff", "least-model-le"
    links = [("derive", "body-in", 1, 0), (le, "body-in", 0, 1), (s, "body-in", 0, 1), ("least-model", "close", 1, 0),
             (le, "close", 0, 1), (s, "close", 0, 1), ("close", "derive", 1, 0), (le, "derive", 0, 1), (s, "derive", 0, 1),
             (t, "horn-sat", 1, 0), (t, "is-horn", 1, 0), (le, "is-horn", 1, 0), (s, "is-horn", 1, 0),
             ("horn-sat", "least-model", 1, 0), (t, "least-model", 0, 1), (le, "least-model", 1, 0), (s, "least-model", 1, 0),
             (s, le, 0, 1), (t, s, 0, 1)]
    relations = [(f"Logic/horn/{user}", f"Logic/horn/{used}", statement, proof) for user, used, statement, proof in links]
    relations.append(("Logic/horn/is-horn", "Logic/cnf/cnf", 1, 0))
    project_map.write_project_map(horn, project_map.build_project_map(records, relations))
    return horn


def test_a_results_local_graph_draws_solid_the_links_its_folders_map_draws(tmp_path: Path) -> None:
    # #884: Horn formula showed one link on the map and three in its local graph.
    _walk(tmp_path, r"""
      const H = 'Logic/horn/', panel = $('.pm-local');
      const names = ['is-horn', 'body-in', 'derive', 'close', 'least-model', 'least-model-le', 'satisfies-least-model-iff',
        'horn-sat', 'horn-sat-eq-true-iff'];
      const short = id => id.startsWith(H) ? id.slice(H.length) : id;
      const card = name => $(`.pm-result[data-result="${H}${name}"]`);
      // "user uses used" for each path drawn under a key starting with `prefix`.
      const drawn = prefix => $$('path[data-key]').filter(path => path.dataset.key.startsWith(prefix)).map(path => {
        if (prefix !== 'croute:') return short(path.getAttribute('data-to')) + ' uses ' + short(path.getAttribute('data-from'));
        const [used, user] = path.dataset.key.slice(prefix.length).split('>');
        return short(user) + ' uses ' + short(used);
      }).sort();
      const touching = (links, name) => links.filter(link => link.startsWith(name + ' uses ') || link.endsWith(' uses ' + name));
      const here = link => !link.includes('Logic/');
      // At rest the map draws 12 of the folder's 19 links, among them Horn formula's three, all used in statements.
      const rest = drawn('croute:');
      assert.strictEqual(rest.length, 12, rest.join('; '));
      assert.deepStrictEqual(touching(rest, 'is-horn'), ['horn-sat-eq-true-iff uses is-horn', 'least-model-le uses is-horn',
        'satisfies-least-model-iff uses is-horn']);
      const faint = {};
      for (const name of names) {
        await press(card(name).querySelector('rect'));
        assert(!panel.hidden, 'a click on ' + name + ' opened no local graph');
        // The local graph's solid links inside the folder are the map's; the links the map leaves out are faint.
        assert.deepStrictEqual(touching(drawn('lr:'), name).filter(here), touching(rest, name), name);
        faint[name] = drawn('li:');
        assert(faint[name].every(link => touching([link], name).length), name + ': ' + faint[name].join('; '));
        $$('path[data-key^="li:"]').forEach(path => {
          assert(path.getAttribute('class').includes('pm-implied'), path.dataset.key);
          assert(path.querySelector('title').textContent.endsWith('; other links imply it, so the map leaves it out'));
        });
        $$('path[data-key^="lr:"]').forEach(path => assert(!path.getAttribute('class').includes('pm-implied'), path.dataset.key));
        emit(app, 'keydown', {key: 'Escape'}); await wait(30);
        assert(panel.hidden);
      }
      // Horn formula's link to the folder beside it stays solid, and none of its links are faint.
      await press(card('is-horn').querySelector('rect'));
      assert(drawn('lr:').includes('is-horn uses Logic/cnf/cnf'));
      emit(app, 'keydown', {key: 'Escape'}); await wait(30);
      assert.deepStrictEqual(faint['is-horn'], []);
      assert.deepStrictEqual(faint['body-in'], ['least-model-le uses body-in', 'satisfies-least-model-iff uses body-in']);
      // A result selected on the map draws the same links faint around it.
      await open('Body of a clause');
      assert(panel.hidden && card('body-in').getAttribute('class').includes('pm-selected'));
      const implied = $$('path[data-key^="croute:"]').filter(path => path.getAttribute('class').includes('pm-implied'))
        .map(path => { const [used, user] = path.dataset.key.slice(7).split('>'); return short(user) + ' uses ' + short(used); }).sort();
      assert.deepStrictEqual(implied, faint['body-in']);
      assert.strictEqual($$('path[data-key^="cflow:"]').filter(path => path.dataset.key.includes('least-model-le')).length, 0);
      assert($(`path[data-key="cflow:${H}body-in>${H}derive"]`), 'no dots flow from body-in to derive');
    """, _horn(tmp_path), hash="#part=Logic/horn")


def test_every_way_out_of_a_local_graph_restores_the_map_and_back_draws_the_graph_where_it_was(tmp_path: Path) -> None:
    _walk(tmp_path, _TO_LAGRANGE + r"""
      const at = id => card(id) ? where(id) : 'not drawn', before = where('lagrange');
      await click('lagrange');
      const inGraph = at('lagrange');
      const ways = {
        Escape: () => emit(app, 'keydown', {key: 'Escape'}),
        'Back to the map': () => emit(panel.querySelector('.pm-local-close'), 'click'),
        Up: () => emit($$('button', $('.pm-tools')).find(b => b.textContent === '↑ Up'), 'click'),
      };
      for (const [way, leave] of Object.entries(ways)) {
        leave(); await wait(30);
        // The map as it was: the search's camera, with Lagrange's theorem still selected.
        assert(panel.hidden, way);
        assert.strictEqual(where('lagrange'), before, way);
        assert(card('lagrange').getAttribute('class').includes('pm-selected'), way);
        history.back(); await wait(40);
        assert(!panel.hidden, way + ', then Back');
        assert.strictEqual(at('lagrange'), inGraph, way + ', then Back');
      }
    """, _groups(tmp_path))


_LONG = "Every finite group whose order a prime p divides has an element of order p"


def _long_focus(tmp_path: Path, title: str = _LONG) -> Path:
    """A result with a long title that uses five others directly, one of them the end of a chain eight long, and that
    two others use."""
    records: list[dict[str, object]] = [
        {"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False},
        {"id": "Algebra", "kind": "scope", "title": "Algebra", "parent": "roadmap", "result": False},
        {"id": "Algebra/groups", "kind": "scope", "title": "Groups", "parent": "Algebra", "result": False},
    ]
    names = ["focus"] + [f"a{k}" for k in range(1, 9)] + [f"b{k}" for k in range(1, 5)] + ["u1", "u2"]
    titles = {"focus": title} | {name: f"Step {name[1:]}" if name[0] == "a" else f"{name.upper()} result" for name in names[1:]}
    records += [{"id": f"Algebra/groups/{name}", "kind": "node", "title": titles[name], "parent": "Algebra/groups", "result": True,
                 "status": "planned"} for name in names]
    g = "Algebra/groups/"
    relations = [(g + "focus", g + used, 1, 0) for used in ("a1", "b1", "b2", "b3", "b4")]
    relations += [(g + f"a{k}", g + f"a{k + 1}", 1, 0) for k in range(1, 8)]
    relations += [(g + user, g + "focus", 1, 0) for user in ("u1", "u2")]
    project_map.write_project_map(tmp_path / "long", project_map.build_project_map(records, relations))
    return tmp_path / "long"


def test_the_focus_card_shows_its_whole_title_and_the_links_into_it_end_apart(tmp_path: Path) -> None:
    _walk(tmp_path, r"""
      (await open('Every finite')).blur();
      const id = 'Algebra/groups/focus', title = args.title, panel = $('.pm-local');
      const rect = $(`.pm-result[data-result="${id}"]`).querySelector('rect');
      await press(rect);
      assert(!panel.hidden);
      function check(label) {
        const card = $(`.pm-result[data-result="${id}"]`).querySelector('rect');
        const top = +card.getAttribute('y'), bottom = top + +card.getAttribute('height');
        // Every line of the title, and the status line under it, inside the card.
        const lines = $$(`text[data-key^="ct:${id}:"]`).sort((a, b) => a.getAttribute('y') - b.getAttribute('y'));
        assert.strictEqual(lines.map(line => line.textContent).join(' '), title, label);
        lines.concat($(`text[data-key="cm:${id}"]`)).forEach(text => {
          const y = +text.getAttribute('y');
          assert(y > top && y < bottom, label + ': "' + text.textContent + '" at ' + y + ', the card ' + top + ' to ' + bottom);
        });
        // The five links into it end at least ARROW_GAP (12 px) apart, each end rounded to a tenth: the focus is sized
        // with a lane to spare for where another link's end across the gap moves one. The arrowheads are 6.4 px across.
        const ends = $$('.pm-card-route').filter(path => path.getAttribute('data-to') === id)
          .map(path => +path.getAttribute('d').match(/L(-?[\d.]+),(-?[\d.]+)$/)[2]).sort((a, b) => a - b);
        assert.strictEqual(ends.length, 5, label);
        ends.slice(1).forEach((y, i) => assert(y - ends[i] >= 11.85, label + ': the links end at ' + ends.join(', ')));
        return Math.round(+card.getAttribute('width'));
      }
      // Level 1 fits the stage; level 3's chain is too long to, so the camera stops at the smallest zoom with titles.
      const wide = check('level 1');
      emit($$('button', panel).find(b => b.textContent === '3'), 'click'); await wait(10);
      assert.strictEqual(check('level 3'), 180, 'the focus, 300 wide, at zoom 0.6');
      assert(wide > 180, String(wide));
    """, _long_focus(tmp_path), before=f"args.title = {json.dumps(_LONG)};")


def test_a_formula_in_the_focus_title_keeps_a_line_spare_and_clear_of_the_status_line(tmp_path: Path) -> None:
    title = r"Every finite group $G$ whose order a prime $p$ divides has an element of order $p$, and so a subgroup of order $p$"
    _walk(tmp_path, r"""
      window.AutoformMath = {refresh: () => Promise.resolve(true)};
      (await open('Every finite')).blur();
      const id = 'Algebra/groups/focus', panel = $('.pm-local');
      const rect = $(`.pm-result[data-result="${id}"]`).querySelector('rect');
      await press(rect);
      assert(!panel.hidden);
      // MathJax sets the title as HTML, clamped to the lines the card holds; every one of them ends above the status
      // line, 11 px type at the card's foot.
      function check(label) {
        const title = $$('.pm-tex.pm-card-title').find(node => node.textContent.startsWith('Every finite'));
        assert(title, label + ': the title is HTML');
        const style = title.getAttribute('style'), top = +style.match(/top:(-?\d+)px/)[1];
        const lines = +style.match(/-webkit-line-clamp:(\d+)/)[1];
        const status = +$(`text[data-key="cm:${id}"]`).getAttribute('y');
        assert(top + 17 * lines <= status - 11, label + ': the title runs to ' + (top + 17 * lines) + ', the status line at ' + status);
        return lines;
      }
      check('level 1');
      emit($$('button', panel).find(b => b.textContent === '3'), 'click'); await wait(10);
      // At zoom 0.6, 180 px wide, the title's plain text takes five lines, and the card holds a sixth.
      assert.strictEqual(check('level 3'), 6);
    """, _long_focus(tmp_path, title))


def _wide_graph(tmp_path: Path, ahead: int) -> Path:
    """A result that builds on a chain four long, with four more results hanging from each of its first three links, and
    that eight results use, ``ahead`` use those and ``ahead`` use those: at level 3, wider than the stage."""
    records: list[dict[str, object]] = [
        {"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False},
        {"id": "Algebra", "kind": "scope", "title": "Algebra", "parent": "roadmap", "result": False},
        {"id": "Algebra/wide", "kind": "scope", "title": "Wide", "parent": "Algebra", "result": False},
    ]
    names = ["focus", "a1", "a2", "a3", "a4"] + [f"d{k}" for k in range(12)] + [f"f{k}" for k in range(8)]
    names += [f"{step}{k}" for step in "gh" for k in range(ahead)]
    records += [{"id": f"Algebra/wide/{name}", "kind": "node", "title": name.upper(), "parent": "Algebra/wide", "result": True,
                 "status": "planned"} for name in names]
    w = "Algebra/wide/"
    relations = [(w + "focus", w + "a1", 1, 0)] + [(w + f"a{k}", w + f"a{k + 1}", 1, 0) for k in range(1, 4)]
    relations += [(w + f"a{1 + k % 3}", w + f"d{k}", 1, 0) for k in range(12)]
    relations += [(w + f"f{k}", w + "focus", 1, 0) for k in range(8)]
    relations += [(w + f"g{k}", w + f"f{k}", 1, 0) for k in range(ahead)] + [(w + f"h{k}", w + f"g{k}", 1, 0) for k in range(ahead)]
    project_map.write_project_map(tmp_path / "wide", project_map.build_project_map(records, relations))
    return tmp_path / "wide"


@pytest.mark.parametrize(("ahead", "shown", "hidden"), [(8, "h0", "a4"), (1, "a4", "h0")])
def test_a_graph_wider_than_the_stage_keeps_the_focus_neighbours_and_shows_the_side_with_more(
    tmp_path: Path, ahead: int, shown: str, hidden: str
) -> None:
    _walk(tmp_path, r"""
      (await open('FOCUS')).blur();
      const card = name => $(`.pm-result[data-result="Algebra/wide/${name}"]`);
      const rect = card('focus').querySelector('rect');
      await press(rect);
      emit($$('button', $('.pm-local')).find(b => b.textContent === '3'), 'click'); await wait(10);
      // Whole across the 1200-pixel stage, or not there at all.
      const whole = name => {
        const node = card(name), box = node && node.querySelector('rect');
        return Boolean(box) && +box.getAttribute('x') >= 0 && +box.getAttribute('x') + +box.getAttribute('width') <= 1200;
      };
      assert(['focus', 'a1', 'f0', 'f7'].every(whole), 'the focus, its direct use and its feeds');
      // Three steps forward of eight each outnumber the far end of the ancestry, and three of one each do not.
      assert(whole(args.shown) && !whole(args.hidden), args.shown + ' is shown and ' + args.hidden + ' is not');
    """, _wide_graph(tmp_path, ahead), before=f"args.shown = {json.dumps(shown)}; args.hidden = {json.dumps(hidden)};")


# Motion, with a clock the walk moves: animation frames see window.clock, and so does performance.now().
_MOTION = r"""
window.matchMedia = () => ({matches: false});
window.clock = 0; window.performance.now = () => window.clock;
const queue = window.requestAnimationFrame;
window.requestAnimationFrame = run => queue(() => run(window.clock));
"""


def test_with_motion_the_cards_fly_out_of_the_map_into_the_graph_and_home_again(tmp_path: Path) -> None:
    _walk(tmp_path, _TO_LAGRANGE + r"""
      // The search's flight to Lagrange's theorem lands first.
      window.clock += 1000; await wait();
      const canvas = $('.pm-stage').querySelector('svg'), ghost = $('.pm-ghost');
      const flying = () => $$('.pm-flying > g'), live = () => $$('.pm-result[data-result]').filter(node => !ghost.contains(node));
      const rectOf = node => ['x', 'y', 'width', 'height'].map(name => +node.querySelector('rect').getAttribute(name));
      const near = (a, b) => a.every((value, i) => Math.abs(value - b[i]) <= 1);
      const mapLagrange = rectOf(card('lagrange')), mapCamera = where('lagrange'), parts = $$('.pm-part').length;
      await click('lagrange');
      // At the start, each card of the graph has a copy where it was on the map, or a dot where its part was, and
      // waits hidden at its own place; the map is all still there.
      assert(!panel.hidden && live().length === 7, String(live().length));
      assert(live().every(node => node.classList.contains('pm-arriving')), 'the cards wait for their copies');
      assert.strictEqual(flying().length, 7);
      const copy = flying().find(node => node.classList.contains('pm-selected')), landing = rectOf(card('lagrange'));
      assert(copy && near(rectOf(copy), mapLagrange), 'Lagrange flies from its card on the map');
      assert.strictEqual($$('.pm-part', ghost).length, parts);
      assert.strictEqual(ghost.style.opacity, '1');
      // Halfway, the map is half faded and the focus halfway to its place.
      window.clock += 240; await wait(1);
      assert.strictEqual(ghost.style.opacity, '0.5');
      assert(near(rectOf(copy), mapLagrange.map((value, i) => (value + landing[i]) / 2)), 'halfway at ' + rectOf(copy));
      // Landed: no copies and no map, and the cards in their places, visible.
      window.clock += 1000; await wait();
      assert.deepStrictEqual([flying().length, ghost.children.length], [0, 0]);
      assert(live().every(node => !node.classList.contains('pm-arriving')), 'every card landed');
      assert(near(rectOf(card('lagrange')), landing));
      // A press during a move ends it where it would have ended.
      emit($$('button', panel).find(b => b.textContent === '3'), 'click'); await wait(5);
      assert(flying().length > 0, 'a level carries the cards too');
      emit(canvas, 'pointerdown', {button: 0, clientX: 5, clientY: 5, pointerId: 2});
      emit(canvas, 'pointerup', {button: 0, clientX: 5, clientY: 5, pointerId: 2}); await wait(5);
      assert.deepStrictEqual([flying().length, ghost.children.length], [0, 0]);
      assert(live().every(node => !node.classList.contains('pm-arriving')), 'a press lands every card');
      // Escape carries the cards home, to the map as it was: its camera, and Lagrange's theorem still selected.
      emit(app, 'keydown', {key: 'Escape'}); await wait(5);
      assert(panel.hidden && flying().length > 0, 'the cards fly home');
      assert(card('lagrange').getAttribute('class').includes('pm-arriving'));
      window.clock += 1000; await wait();
      assert.deepStrictEqual([flying().length, ghost.children.length], [0, 0]);
      assert.strictEqual(where('lagrange'), mapCamera);
      assert(card('lagrange').getAttribute('class').includes('pm-selected'));
      assert(!card('lagrange').getAttribute('class').includes('pm-arriving'));
    """, _groups(tmp_path), before=_MOTION)


def test_with_motion_a_formula_title_the_graph_leaves_fades_out_with_the_map(tmp_path: Path) -> None:
    library = tmp_path / "formulas"
    project_map.write_project_map(library, project_map.build_project_map([
        {"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False},
        {"id": "Algebra", "kind": "scope", "title": "Algebra", "parent": "roadmap", "result": False, "area": "Algebra"},
        {"id": "Algebra/order", "kind": "scope", "title": "Orders", "parent": "Algebra", "result": False, "navigation": "module"},
        {"id": "Algebra/order/abel", "kind": "node", "title": r"Abel summation for $\mathbb{R}$", "parent": "Algebra/order",
         "result": True, "status": "planned"},
        {"id": "Algebra/order/lagrange", "kind": "node", "title": "Lagrange's theorem", "parent": "Algebra/order", "result": True,
         "status": "planned"},
        {"id": "Algebra/order/index", "kind": "node", "title": "Index of $H$ in $G$", "parent": "Algebra/order", "result": True,
         "status": "planned"},
    ], [("Algebra/order/abel", "Algebra/order/lagrange", 1, 0)]))
    _walk(tmp_path, r"""
      window.AutoformMath = {refresh: () => Promise.resolve(true)};
      (await open('abel')).blur();
      window.clock += 1000; await wait();
      const ghost = $('.pm-tex-ghost'), index = () => $$('.pm-tex').find(node => node.textContent.startsWith('Index of'));
      assert(index() && !ghost.contains(index()), "Index's formula title is HTML on the map");
      const rect = $('.pm-result[data-result="Algebra/order/abel"]').querySelector('rect');
      await press(rect);
      // The graph of Abel summation leaves Index out: its title fades with the map, while Abel's waits for its card.
      assert(!$('.pm-local').hidden && ghost.contains(index()) && ghost.style.opacity === '1');
      assert($$('.pm-tex').find(node => node.textContent.startsWith('Abel')).classList.contains('pm-arriving'));
      window.clock += 240; await wait(1);
      assert.strictEqual(ghost.style.opacity, '0.5');
      window.clock += 1000; await wait();
      assert(ghost.children.length === 0 && !index(), 'gone once the cards land');
    """, library, before=_MOTION)


def test_on_the_bundled_example_a_result_opens_its_local_graph_a_click_inside_moves_it_and_back_returns(tmp_path: Path) -> None:
    # Hubs, via edges and the cap need a larger library than the example (the synthetic one in test_project_map_local).
    blueprint = tmp_path / "project/blueprint"
    shutil.copytree(_EXAMPLE / "blueprint", blueprint)
    render.render_site(blueprint, tmp_path / "site", lean_root=blueprint.parent)
    _walk(tmp_path, r"""
      await wait(20);
      const card = id => $(`.pm-result[data-result="${id}"]`), panel = $('.pm-local');
      const title = () => panel.querySelector('.pm-local-title strong').textContent;
      const where = id => ['x', 'y', 'width'].map(name => card(id).querySelector('rect').getAttribute(name)).join();
      const click = async id => {
        const rect = card(id).querySelector('rect');
        await press(rect);
      };
      const recovery = 'infimum-loss/theorems/supervision-recovery', before = where(recovery);
      await click(recovery);
      // All six results it builds on, across both chapters: two used in its statement, two only in its proof, and
      // full supervision, which it uses directly though a result it uses in its proof already uses it.
      assert.strictEqual(title(), 'Supervision recovery');
      assert.strictEqual(panel.querySelector('.pm-local-count').textContent, '6 / 6');
      assert.deepStrictEqual($$('.pm-result').map(node => node.getAttribute('data-result')).sort(), [
        'full-supervision/definitions/full-supervision', 'infimum-loss/definitions/eligibility', 'infimum-loss/definitions/non-ambiguity',
        'infimum-loss/theorems/infimum-loss', 'infimum-loss/theorems/non-ambiguity-determinism',
        'infimum-loss/theorems/supervision-non-ambiguous', recovery]);
      const routes = $$('.pm-card-route').map(path => path.querySelector('title').textContent);
      assert(['Supervision recovery uses Full supervision', 'Supervision recovery uses Infimum loss',
        'Supervision recovery uses Non-ambiguity determinism in its proof'].every(route => routes.includes(route)), routes.join('; '));
      // A click inside moves the graph; Back returns to the result it opened on, and then to the map as it was.
      await click('infimum-loss/theorems/infimum-loss');
      assert.strictEqual(title(), 'Infimum loss');
      history.back(); await wait(40);
      assert.strictEqual(title(), 'Supervision recovery');
      history.back(); await wait(40);
      assert(panel.hidden && card(recovery).getAttribute('class').includes('pm-selected'));
      assert.strictEqual(where(recovery), before);
    """, tmp_path / "site" / project_map.MAP_DIRECTORY, hash="#result=infimum-loss/theorems/supervision-recovery")


def test_keyboard_focus_stays_on_the_graph_after_a_chip_and_on_the_map_after_closing(tmp_path: Path) -> None:
    _walk(tmp_path, _TO_LAGRANGE + r"""
      await click('lagrange');
      emit(panel.querySelector('[data-level="3"]'), 'click'); await wait(10);
      // A chip pressed from the keyboard goes with the panel it was in; focus goes to the hub's card. The chips are under
      // Details, which a keyboard opens first.
      const details = panel.querySelector('.pm-local-details');
      details.focus(); emit(details, 'click');
      assert.strictEqual(details.getAttribute('aria-expanded'), 'true');
      const chip = panel.querySelector('.pm-hub');
      chip.focus(); emit(chip, 'click'); await wait(40);
      assert.strictEqual(panel.querySelector('.pm-local-title strong').textContent, 'Group');
      assert.strictEqual(document.activeElement, card('group'));
      // "Back to the map" hides the panel it is in; focus goes to the selection's card on the map.
      const close = panel.querySelector('.pm-local-close');
      close.focus(); emit(close, 'click'); await wait(30);
      assert(panel.hidden);
      assert.strictEqual(document.activeElement, card('lagrange'));
    """, _groups(tmp_path))


def test_the_second_press_of_a_double_click_opens_nothing_in_the_graph_the_first_drew(tmp_path: Path) -> None:
    _walk(tmp_path, _TO_LAGRANGE + r"""
      await click('lagrange');
      const title = () => panel.querySelector('.pm-local-title strong').textContent;
      // The browser counts the presses on the mousedown between pointerdown and pointerup.
      const pressCounted = async (id, detail) => {
        const rect = card(id).querySelector('rect');
        emit(rect, 'pointerdown', {button: 0, pointerId: 1}); emit(rect, 'mousedown', {button: 0, detail});
        emit(rect, 'pointerup', {button: 0, pointerId: 1}); await wait(40);
      };
      await pressCounted('index', 2);
      assert.strictEqual(title(), "Lagrange's theorem");
      emit(panel.querySelector('[data-level="3"]'), 'click', {detail: 2}); await wait(10);
      assert.strictEqual(level(), '1');
      // A press of its own still moves the graph.
      await pressCounted('index', 1);
      assert.strictEqual(title(), 'Index');
    """, _groups(tmp_path))


def test_escape_after_the_stage_turns_finds_the_selection_in_the_new_packing(tmp_path: Path) -> None:
    _walk(tmp_path, _TO_LAGRANGE + r"""
      await click('lagrange');
      // The stage turns portrait: the world is packed again for it, and the graph stays open.
      window.Element.prototype.getBoundingClientRect = () => new window.DOMRect(0, 0, 600, 900);
      window.resizeNow(); await wait(20);
      assert(!panel.hidden);
      // Escape lands on Lagrange's theorem where the new packing put it, as a search lands it: across the middle, a
      // third of the way down.
      emit(app, 'keydown', {key: 'Escape'}); await wait(30);
      assert(panel.hidden && card('lagrange').getAttribute('class').includes('pm-selected'));
      const box = card('lagrange').querySelector('rect'), get = name => +box.getAttribute(name);
      const at = [get('x') + get('width') / 2, get('y') + get('height') / 2];
      assert(Math.abs(at[0] - 300) < 2 && Math.abs(at[1] - 270) < 2, at.join());
    """, _groups(tmp_path), before="window.ResizeObserver = class { constructor(run) { window.resizeNow = run; } observe() {} };")


def test_every_hub_a_result_builds_on_can_be_opened_past_the_twelfth(tmp_path: Path) -> None:
    hubs, part = tmp_path / "hubs", "Algebra/hubs"
    records: list[dict[str, object]] = [
        {"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False},
        {"id": "Algebra", "kind": "scope", "title": "Algebra", "parent": "roadmap", "result": False},
        {"id": part, "kind": "scope", "title": "Hubs", "parent": "Algebra", "result": False},
    ]
    # The focus and ten others each use thirteen hubs.
    users = [f"{part}/focus"] + [f"{part}/u{k}" for k in range(10)]
    records += [{"id": node, "kind": "node", "title": node.rsplit("/", 1)[1], "parent": part, "result": True, "status": "planned"}
                for node in users]
    records += [{"id": f"{part}/h{k:02d}", "kind": "node", "title": f"Hub {k:02d}", "parent": part, "result": True,
                 "status": "planned"} for k in range(13)]
    relations = [(user, f"{part}/h{k:02d}", 1, 0) for user in users for k in range(13)]
    project_map.write_project_map(hubs, project_map.build_project_map(records, relations))
    _walk(tmp_path, r"""
      await wait(20);
      const rect = $('.pm-result[data-result="Algebra/hubs/focus"]').querySelector('rect');
      await press(rect);
      const panel = $('.pm-local'), chips = () => $$('.pm-hub', panel);
      assert.strictEqual(panel.querySelector('.pm-local-count').textContent, '13 / 13');
      assert.strictEqual(chips().length, 12);
      // Details shows the chips; its state is its own, not the "+1 more" button's.
      const details = () => panel.querySelector('.pm-local-details');
      emit(details(), 'click');
      assert.strictEqual(details().getAttribute('aria-expanded'), 'true');
      assert.strictEqual(panel.querySelector('.pm-local-extra').hidden, false);
      // The thirteenth is a press away, and opens its own graph, with Details still open.
      const more = panel.querySelector('.pm-chips-more');
      assert.strictEqual(more.textContent, '+1 more');
      emit(more, 'click'); await wait(10);
      assert.strictEqual(chips().length, 13);
      assert.strictEqual(document.activeElement, chips()[12]);
      emit(chips()[12], 'click'); await wait(40);
      assert.strictEqual(panel.querySelector('.pm-local-title strong').textContent, 'Hub 12');
      assert.deepStrictEqual([details().getAttribute('aria-expanded'), panel.querySelector('.pm-local-extra').hidden], ['true', false]);
    """, hubs, hash="#result=Algebra/hubs/focus")


def test_a_result_that_builds_only_on_hubs_counts_them(tmp_path: Path) -> None:
    _walk(tmp_path, _TO_LAGRANGE + r"""
      // Subgroup and every exercise use only Group, a hub: the panel lists it and counts it. Subgroup's level 2 reaches
      // forward, so it offers levels and the count names the level.
      await click('lagrange');
      await click('subgroup');
      const count = () => panel.querySelector('.pm-local-count').textContent, chips = () => $$('.pm-hub', panel).map(chip => chip.textContent);
      assert.deepStrictEqual([count(), chips()], ['1 / 1', ['Group']]);
      assert.strictEqual($('.pm-sr').textContent, 'Local graph of Subgroup, level 1. Showing 1 of 1 result it builds on');
    """, _groups(tmp_path))


def test_a_level_that_adds_nothing_cannot_be_chosen_and_a_graph_where_none_adds_shows_no_levels(tmp_path: Path) -> None:
    _walk(tmp_path, _TO_LAGRANGE + r"""
      const button = n => panel.querySelector(`[data-level="${n}"]`);
      const title = () => panel.querySelector('.pm-local-title strong').textContent;
      await click('lagrange');
      // Lagrange's theorem's level 2 draws what its level 1 does: Group, all that level 3 adds, is four steps back.
      assert.deepStrictEqual([1, 2, 3].map(n => button(n).getAttribute('aria-disabled')), [null, 'true', null]);
      assert.strictEqual(button(2).title, 'Shows nothing more than level 1');
      emit(button(2), 'click'); await wait(10);
      assert.strictEqual(level(), '1');
      // Level 3, chosen here, carries over to Index, whose level 3 adds nothing to its level 2: level 2 is pressed,
      // and the choice comes back with Lagrange's theorem.
      emit(button(3), 'click'); await wait(10);
      await click('index');
      assert.deepStrictEqual([title(), level(), button(3).getAttribute('aria-disabled')], ['Index', '2', 'true']);
      history.back(); await wait(40);
      assert.deepStrictEqual([title(), level()], ["Lagrange's theorem", '3']);
      // Group builds on nothing, but its levels reach forward: two steps to Coset and Lagrange's theorem, three to
      // what uses those.
      const disabled = () => [1, 2, 3].map(n => button(n).getAttribute('aria-disabled'));
      emit(panel.querySelector('.pm-hub'), 'click'); await wait(40);
      assert.deepStrictEqual([title(), disabled(), level()], ['Group', [null, null, null], '3']);
      // An exercise builds only on Group, a hub every level lists, and nothing builds on it: it offers no levels.
      const exercise = $('.pm-result[data-result="Algebra/exercises/e0"]').querySelector('rect');
      await press(exercise);
      assert.deepStrictEqual([title(), panel.querySelector('.pm-local-levels')], ['Exercise 0', null]);
      history.back(); await wait(40);
      // Subgroup builds only on Group; its level 2 reaches two steps forward, and its level 3 adds nothing more.
      await click('subgroup');
      assert.deepStrictEqual([title(), disabled(), level()], ['Subgroup', [null, null, 'true'], '2']);
      // The choice survives all three: Lagrange's theorem, among what Subgroup feeds into, opens at level 3 again.
      await click('lagrange');
      assert.deepStrictEqual([title(), level()], ["Lagrange's theorem", '3']);
      // Pressing 2 where it stands in for 3 makes 2 the choice: back at Lagrange's theorem, whose level 2 adds
      // nothing, level 1 is drawn.
      await click('index');
      emit(button(2), 'click'); await wait(10);
      assert.deepStrictEqual([title(), level()], ['Index', '2']);
      await click('lagrange');
      assert.deepStrictEqual([title(), level()], ["Lagrange's theorem", '1']);
      // Back to Index keeps that choice.
      history.back(); await wait(40);
      assert.strictEqual(title(), 'Index');
      await click('lagrange');
      assert.deepStrictEqual([title(), level()], ["Lagrange's theorem", '1']);
    """, _groups(tmp_path))


def test_escape_from_a_local_graph_opened_with_nothing_selected_returns_to_the_part_in_view(tmp_path: Path) -> None:
    _walk(tmp_path, r"""
      const canvas = $('.pm-stage').querySelector('svg'), trail = () => $$('li', $('.pm-trail')).map(li => li.textContent);
      const card = id => $(`.pm-result[data-result="Algebra/groups/${id}"]`);
      // Zoom into Groups, so the view follows the part it is in, with nothing selected.
      for (let i = 0; i < 12 && !(card('lagrange') && card('lagrange').getAttribute('class').includes('pm-card')); i++) {
        const box = card('lagrange').querySelector('rect'), x = +box.getAttribute('x') + box.getAttribute('width') / 2;
        emit(canvas, 'wheel', {deltaX: 0, deltaY: -200, ctrlKey: true, clientX: x, clientY: +box.getAttribute('y') + 10}); await wait(6);
      }
      await wait(20);
      assert.deepStrictEqual(trail(), ['Library', 'Algebra', 'Groups']);
      const where = () => ['x', 'y', 'width'].map(name => card('lagrange').querySelector('rect').getAttribute(name)).join();
      const before = where(), rect = card('lagrange').querySelector('rect');
      await press(rect);
      assert(!$('.pm-local').hidden);
      emit(app, 'keydown', {key: 'Escape'}); await wait(30);
      // Nothing selected, the same camera, and the trail and reading pane on Groups, as before the click.
      assert($('.pm-local').hidden && !$('.pm-result.pm-selected'));
      assert.strictEqual(where(), before);
      assert.deepStrictEqual(trail(), ['Library', 'Algebra', 'Groups']);
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Groups');
    """, _groups(tmp_path))


def test_without_its_relations_file_a_click_on_a_result_still_selects_it(tmp_path: Path) -> None:
    _walk(tmp_path, _TO_LAGRANGE + r"""
      await click('index');
      assert(panel.hidden, 'no local graph without its data');
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Index');
      assert(card('index').getAttribute('class').includes('pm-selected'));
      assert($('.pm-hint').textContent.includes('relations.json'), $('.pm-hint').textContent);
      errors.splice(0);
    """, _groups(tmp_path), fail="relations.json")


def test_a_relations_file_from_another_build_opens_no_graph_and_the_click_still_selects(tmp_path: Path) -> None:
    # A deploy between the two downloads pairs search.json with relations.json from another build: one with a result
    # fewer, or one with as many results and one renamed.
    for name, other in (("fewer", {"exercises": 9}), ("renamed", {"prefix": "x"})):
        groups = _groups(tmp_path / name)
        shutil.copy(_groups(tmp_path / name / "other", **other) / "relations.json", groups / "relations.json")
        _walk(tmp_path / name, _TO_LAGRANGE + r"""
          await click('index');
          assert(panel.hidden, 'no local graph from two builds');
          assert.strictEqual($('.pm-reader').querySelector('h2').textContent, 'Index');
          assert(card('index').getAttribute('class').includes('pm-selected'));
          const hint = $('.pm-hint').textContent;
          assert(hint.includes('relations.json and search.json are from different builds'), hint);
          errors.splice(0);
        """, groups)


def test_a_part_file_that_arrives_late_does_not_take_the_map_back(tmp_path: Path) -> None:
    groups = "parts/" + project_map.part_file("Algebra/groups")
    assert groups != "parts/" + project_map.part_file("Analysis/series")
    _walk(tmp_path, r"""
      const search = $('.pm-search').querySelector('input'), go = async query => {
        await open(query);
      };
      // The reading pane keeps the title's TeX for MathJax.
      const ABEL = 'Abel summation for \\(\\mathbb{R}\\)';
      // Lagrange's part is still loading when the reader asks for Abel summation instead.
      await go('Subgroup.card_dvd');
      await go('abel_summation');
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, ABEL);
      net.release('GROUPS'); await wait(40);
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, ABEL);
      assert.strictEqual(location.hash, '#result=' + encodeURIComponent('Analysis/series/abel'));
    """.replace("GROUPS", groups), hold=groups)


def test_a_file_that_failed_once_loads_when_asked_again(tmp_path: Path) -> None:
    groups = "parts/" + project_map.part_file("Algebra/groups")
    _walk(tmp_path, r"""
      // The opening's request for Groups failed: the map says so where it can be seen.
      assert($('.pm-hint').textContent.startsWith('Something went wrong'), $('.pm-hint').textContent);
      await open('Subgroup.card_dvd');
      // Asked again, the file loads, and the warning goes.
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, "Lagrange's theorem");
      assert.strictEqual(net.log.filter(name => name === 'GROUPS').length, 2);
      assert(!$('.pm-hint').textContent.startsWith('Something went wrong'), $('.pm-hint').textContent);
      // The one failure the network caused is the only error logged.
      assert.deepStrictEqual(errors.map(error => error.split('\n')[0]), ['TypeError: the network dropped GROUPS']); errors.length = 0;
    """.replace("GROUPS", groups), fail=groups)


def test_history_holds_one_entry_per_place_and_the_camera_a_flight_ends_at(tmp_path: Path) -> None:
    _walk(tmp_path, r"""
      // A deep link is one entry, and it shows its result.
      assert.strictEqual(history.length, 1);
      assert.strictEqual($('.pm-reader').querySelector('h2').textContent, "Lagrange's theorem");
      const card = () => ['x', 'y', 'width'].map(name => Math.round(+$('.pm-result.pm-selected').querySelector('rect').getAttribute(name))).join();
      // Going to the same place again is not a new entry.
      const whole = $$('button').find(b => b.textContent === 'Whole project');
      emit(whole, 'click'); await wait(30);
      const entries = history.length;
      emit(whole, 'click'); await wait(30);
      for (let i = 0; i < 3; i++) { emit($('.pm-stage').querySelector('svg'), 'keydown', {key: 'Escape'}); await wait(5); }
      assert.strictEqual(history.length, entries);
      // Back and Forward return to the camera the flight to Lagrange's theorem ended at.
      history.back(); await wait(40);
      const arrived = card();
      history.forward(); await wait(40);
      history.back(); await wait(40);
      assert.strictEqual(card(), arrived);
      // Back before the camera write lands, then Forward: the entry was pushed before the flight, and still ends there.
      history.forward(); await wait(40);
      emit(whole, 'click'); await wait(30);
      const before = history.length, input = $('.pm-search').querySelector('input');
      input.value = 'Lagrange'; emit(input, 'focus'); emit(input, 'input'); await wait(20); emit(input, 'input'); await wait(5);
      emit(input, 'keydown', {key: 'Enter'});
      for (let i = 0; i < 50 && history.length === before; i++) await new Promise(resolve => setImmediate(resolve));
      history.back(); await wait(40);
      history.forward(); await wait(40);
      assert.strictEqual(card(), arrived);
    """, hash="#result=" + "Algebra%2Fgroups%2Flagrange")


def test_a_title_held_at_the_top_is_drawn_as_in_its_band(tmp_path: Path) -> None:
    sections = ["Sylow theorems and their applications", "Group actions", "Sylow subgroups of finite groups and their normalisers",
                "Solvable and nilpotent groups", "The structure of finite abelian groups and their duals", "Representations of finite groups"]
    records: list[dict[str, object]] = [
        {"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False},
        {"id": "A", "kind": "scope", "title": "Algebra", "parent": "roadmap", "result": False},
        {"id": "B", "kind": "scope", "title": "Analysis", "parent": "roadmap", "result": False},
    ]
    for index, title in enumerate(sections):
        records.append({"id": f"A/s{index}", "kind": "scope", "title": title, "parent": "A", "result": False})
        records += [{"id": f"A/s{index}/r{n}", "kind": "node", "title": f"Result {n}", "parent": f"A/s{index}", "result": True,
                     "status": "planned"} for n in range(8)]
    records += [{"id": f"B/r{n}", "kind": "node", "title": f"Result {n}", "parent": "B", "result": True, "status": "planned"} for n in range(5)]
    sectioned = tmp_path / "sectioned"
    project_map.write_project_map(sectioned, project_map.build_project_map(records, []))
    _walk(tmp_path, r"""
      // Its size, lines and results line; a long title in a one-line band, and one wrapped in a two-line band.
      const drawn = id => {
        const lines = $$('.pm-title').filter(t => (t.dataset.key || '').startsWith('lt:' + id + ':'));
        return {size: (/font-size:(\d+)px/.exec(lines[0].getAttribute('style') || '') || [0, '15'])[1], lines: lines.map(t => t.textContent),
          meta: $$('.pm-meta').some(m => m.dataset.key === 'lm:' + id)};
      };
      const ids = ['A/s0', 'A/s2'], before = ids.map(drawn);
      assert(before.every(title => title.size > 15 && title.meta), JSON.stringify(before));
      // Panned until the top row runs above the stage, under the pinned "Algebra", where their titles are held.
      emit($('.pm-stage').querySelector('svg'), 'wheel', {deltaX: 0, deltaY: 120, clientX: 10, clientY: 10}); await wait(20);
      assert(ids.every(id => $$('.pm-backdrop').some(b => b.dataset.key === 'lb:' + id)), 'the titles are held');
      assert.deepStrictEqual(ids.map(drawn), before);
    """, sectioned, hash="#part=A")


def test_titles_always_draw_above_backdrops(tmp_path: Path) -> None:
    _walk(tmp_path, r"""
      const canvas = $('.pm-stage').querySelector('svg');
      const check = () => {
        const nodes = []; (function walk(node) { nodes.push(node); Array.from(node.children).forEach(walk); })(canvas);
        const kind = node => (node.getAttribute && node.getAttribute('class') || '');
        const lastBackdrop = nodes.findLastIndex(node => kind(node).includes('pm-backdrop'));
        const firstTitle = nodes.findIndex(node => kind(node).includes('pm-title'));
        assert(lastBackdrop < 0 || firstTitle < 0 || lastBackdrop < firstTitle, 'a backdrop is drawn over a title');
        return lastBackdrop >= 0;
      };
      // Zooming into the topics turns some titles into overlays on backdrops, after others were drawn.
      const big = $$('.pm-part').find(n => n.getAttribute('data-part') === 'Big').querySelector('rect');
      const x = +big.getAttribute('x') + big.getAttribute('width') / 2, y = +big.getAttribute('y') + big.getAttribute('height') / 2;
      let backdrops = check();
      for (let i = 0; i < 10; i++) { emit(canvas, 'wheel', {deltaX: 0, deltaY: -150, ctrlKey: true, clientX: x, clientY: y}); await wait(10); backdrops = check() || backdrops; }
      assert(backdrops, 'some title went over its box');
    """, _wide(tmp_path))


def test_the_outline_keeps_focus_when_a_region_arrives(tmp_path: Path) -> None:
    analysis = "parts/" + project_map.part_file("Analysis")
    _walk(tmp_path, r"""
      const button = () => $$('button', $('.pm-side')).find(b => b.dataset.part === 'Algebra');
      button().focus();
      net.release('ANALYSIS'); await wait(40);
      // The outline now lists Analysis's parts, and focus is still on Algebra's row.
      assert($$('button', $('.pm-side')).some(b => b.dataset.part === 'Analysis/series'), 'the outline grew');
      assert.strictEqual(document.activeElement, button());
    """.replace("ANALYSIS", analysis), hold=analysis)


def test_escape_and_up_go_back_one_level_at_a_time(tmp_path: Path) -> None:
    _walk(tmp_path, r"""
      const trail = () => $$('li', $('.pm-trail')).map(li => li.textContent), escape = async () => { emit(app, 'keydown', {key: 'Escape'}); await wait(30); };
      const search = $('.pm-search').querySelector('input');
      await open('Subgroup.card_dvd');
      search.blur();
      assert.deepStrictEqual(trail(), ['Library', 'Algebra', 'Groups', "Lagrange's theorem"]);
      // The first Escape lets go of the result; each one after goes up a level.
      await escape();
      assert.deepStrictEqual(trail(), ['Library', 'Algebra', 'Groups']);
      await escape();
      assert.deepStrictEqual(trail(), ['Library', 'Algebra']);
      await escape();
      assert.deepStrictEqual(trail(), ['Library']);
      // The Up button goes from a result to its part, then to the part around that.
      search.value = 'Subgroup.card_dvd'; emit(search, 'input'); await wait(5); emit(search, 'keydown', {key: 'Enter'}); await wait(40);
      const up = $$('button').find(b => b.getAttribute('aria-label') === 'Up one level');
      emit(up, 'click'); await wait(40);
      assert.deepStrictEqual(trail(), ['Library', 'Algebra', 'Groups']);
      emit(up, 'click'); await wait(40);
      assert.deepStrictEqual(trail(), ['Library', 'Algebra']);
    """)


def test_modified_keys_and_a_release_off_the_map_leave_the_view_alone(tmp_path: Path) -> None:
    _walk(tmp_path, r"""
      const canvas = $('.pm-stage').querySelector('svg');
      const left = () => +$$('.pm-part').find(n => n.getAttribute('data-part') === 'Algebra').querySelector('rect').getAttribute('x');
      const start = left();
      // Command-Left and Alt-Left are the browser's Back, and Control-0 resets its zoom: the map lets them through.
      for (const key of [{key: 'ArrowLeft', metaKey: true}, {key: 'ArrowLeft', altKey: true}, {key: '0', ctrlKey: true}]) {
        const event = emit(canvas, 'keydown', key); await wait(10);
        assert.strictEqual(event.defaultPrevented, false, JSON.stringify(key));
      }
      assert.strictEqual(left(), start);
      emit(canvas, 'keydown', {key: 'ArrowLeft'}); await wait(10);
      assert.notStrictEqual(left(), start, 'a plain arrow still pans');
      // A press released off the map sends no pointerup here; the next move, with no button down, pans nothing.
      const moved = left();
      emit(canvas, 'pointerdown', {button: 0, buttons: 1, pointerType: 'mouse', pointerId: 1, clientX: 300, clientY: 300});
      emit(canvas, 'pointermove', {buttons: 0, pointerType: 'mouse', pointerId: 1, clientX: 360, clientY: 300}); await wait(10);
      assert.strictEqual(left(), moved);
    """)


def test_a_pinch_zooms_and_back_from_an_outline_part_keeps_the_pane(tmp_path: Path) -> None:
    _walk(tmp_path, r"""
      const canvas = $('.pm-stage').querySelector('svg'), reader = $('.pm-reader');
      const width = () => +$$('.pm-part').find(n => n.getAttribute('data-part') === 'Algebra').querySelector('rect').getAttribute('width');
      // Two fingers spreading from 100 to 200 px apart zoom twice as close, and lifting them picks nothing.
      const touch = (type, id, x) => emit(canvas, type, {button: 0, pointerType: 'touch', pointerId: id, clientX: x, clientY: 300});
      const before = width();
      touch('pointerdown', 1, 300); touch('pointerdown', 2, 400); touch('pointermove', 2, 500); await wait(10);
      assert(Math.abs(width() / before - 2) < 0.01, String(width() / before));
      touch('pointerup', 2, 500); touch('pointerup', 1, 300); await wait(10);
      assert.strictEqual($$('.pm-part').filter(n => n.getAttribute('class').includes('pm-picked')).length, 0);
      // Back from a part chosen in the outline returns the reading pane to where it was scrolled.
      emit($$('button').find(b => b.textContent === 'Whole project'), 'click'); await wait(30);
      reader.scrollTop = 120;
      emit($$('button', $('.pm-side')).find(b => b.dataset.part === 'Analysis'), 'click'); await wait(40);
      assert.strictEqual(reader.scrollTop, 0, 'the part opens at the top of its pane');
      history.back(); await wait(40);
      assert.strictEqual(reader.scrollTop, 120);
    """)


def test_titles_with_formulas_are_typeset_once_by_the_sites_mathjax(tmp_path: Path) -> None:
    library = tmp_path / "formulas"
    project_map.write_project_map(library, project_map.build_project_map([
        {"id": "roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False},
        {"id": "Algebra", "kind": "scope", "title": "Algebra", "parent": "roadmap", "result": False, "area": "Algebra"},
        {"id": "Algebra/order", "kind": "scope", "title": "Groups of order $p^2$", "parent": "Algebra", "result": False,
         "navigation": "module"},
        {"id": "Algebra/order/abel", "kind": "node", "title": r"Abel summation for $\mathbb{R}$", "parent": "Algebra/order",
         "result": True, "status": "planned"},
        {"id": "Algebra/order/lagrange", "kind": "node", "title": "Lagrange's theorem", "parent": "Algebra/order", "result": True,
         "status": "planned"},
        {"id": "Algebra/order/price", "kind": "node", "title": "A $5 bound", "parent": "Algebra/order", "result": True,
         "status": "planned"},
    ], []))
    _walk(tmp_path, r"""
      const canvas = $('.pm-stage').querySelector('svg'), layer = $('.pm-tex-layer');
      const show = async () => {
        await open('abel');
      };
      const svgText = () => $$('text').map(node => node.textContent).join(' | ');
      // Without the site's MathJax, a formula is drawn as readable SVG text.
      await show();
      assert(svgText().includes('Abel summation for ℝ'), svgText());
      assert.strictEqual(layer.children.length, 0);
      // With it, the titles with formulas move to HTML for MathJax to set, each once; the others stay SVG text.
      const asked = [];
      window.AutoformMath = {refresh: root => { asked.push(root); return Promise.resolve(true); }};
      emit(canvas, 'keydown', {key: '+'}); await wait(20);
      const card = $$('.pm-tex').find(node => node.classList.contains('pm-card-title'));
      assert(card, 'the card title is HTML');
      assert.deepStrictEqual($$('.arithmatex', card).map(node => node.textContent), ['\\(\\mathbb{R}\\)']);
      assert(!svgText().includes('Abel summation'), svgText());
      assert(svgText().includes("Lagrange's theorem") && svgText().includes('A $5 bound'), svgText());
      assert($$('.pm-tex').every(node => node.querySelector('.arithmatex')), 'only titles with formulas are HTML');
      assert(asked.includes(layer), 'the layer is handed to MathJax');
      // Out of view the title leaves the stage; back in view the same node returns without another pass.
      for (let i = 0; i < 12; i++) { emit(canvas, 'keydown', {key: '-'}); await wait(5); }
      await wait(20);
      assert(!card.parentNode, 'zoomed out, the card title is gone');
      card.appendChild(document.createElement('mjx-container'));
      const passes = asked.length;
      await show();
      assert.strictEqual(card.parentNode, layer);
      assert.strictEqual(asked.filter(root => root === layer).length, asked.slice(0, passes).filter(root => root === layer).length);
    """, library)


# The map in the book: the book's own page and explorer, with the site's map script loaded into its stage. Every element
# is 1200 by 800 pixels, and the map's reads are recorded with the options they were sent with. jsdom loads no
# stylesheet, which the map waits for: styleMap() reports its load.
_IN_BOOK = (
    "window.Element.prototype.getBoundingClientRect = () => new window.DOMRect(0, 0, 1200, 800);"
    " var reads = []; net.route = (href, init) => { if (href.includes('/map/data/')) reads.push(init); };"
    " var styleMap = async () => { $$('link[rel=\"stylesheet\"]').find(link => link.href.endsWith('/project-map.css'))"
    ".dispatchEvent(new window.Event('load')); await tick(300); };"
)


@pytest.fixture(scope="module")
def example_site(tmp_path_factory: pytest.TempPathFactory) -> Path:
    project = tmp_path_factory.mktemp("example") / "project"
    shutil.copytree(_EXAMPLE, project, ignore=shutil.ignore_patterns(".lake", "site", "site-src"))
    return build_site(project)


def test_in_the_book_the_map_reads_through_the_router_and_a_pick_moves_the_books_address(example_site: Path) -> None:
    """The book owns the address and history: the map follows data-map-start and asks for a pick with an
    autoform-map-select event; its files come through the book's router (docs/explorer-design.md)."""
    run_book(example_site, "roadmap/infimum-loss/", r"""
      await styleMap();
      const map = host().querySelector('.bp-dag-stage > .bp-whole-map');
      assert(map && map.dataset.pmReady, "the map mounts in the book's stage");
      assert(!host().querySelector('.bp-dag-map-loading, .bp-dag-map-unavailable'), 'its loading note goes once it shows');
      assert(reads.length && reads.every(init => init && init.credentials === 'same-origin' && init.signal), 'read by the router');
      assert.equal(host().dataset.mapStart, 'infimum-loss');
      // A pick on the map: the book opens the statement, as a new history entry, and the map follows it.
      const id = 'infimum-loss/theorems/supervision-recovery', entries = window.history.length;
      emit(map.querySelector(`.pm-result[data-result="${id}"] rect`), 'pointerdown', {button: 0, pointerId: 1});
      emit(map.querySelector(`.pm-result[data-result="${id}"] rect`), 'pointerup', {button: 0, pointerId: 1}); await tick(500);
      assert.equal(location.hash, '#theorems-supervision-recovery');
      assert.equal(window.history.length, entries + 1);
      assert.equal($('.bp-reading-current').getAttribute('data-autoform-node-id'), id);
      assert.equal(host().dataset.mapStart, id); assert(host().classList.contains('bp-dag-has-selection'));
      await back();
      assert.equal(location.hash, ''); assert.equal(host().dataset.mapStart, 'infimum-loss');
    """, map="load", before=_IN_BOOK)


def test_in_the_book_a_part_opened_on_the_map_keeps_its_arrows_once_the_stage_turns(example_site: Path) -> None:
    """In the book, two clicks on Full Supervision open it on the map, and the book follows to its page: its arrows to
    Infimum Loss show. The stage then turns portrait, the map packs the world again and the book shows the part again,
    which stays opened, with its arrows, framed again for the turned stage. Scrolled a pixel, it keeps them."""
    run_book(example_site, "roadmap/", r"""
      await styleMap();
      const map = host().querySelector('.bp-dag-stage > .bp-whole-map');
      const tap = async id => {
        const rect = map.querySelector(`.pm-part[data-part="${id}"] rect`);
        emit(rect, 'pointerdown', {button: 0, pointerId: 1}); emit(rect, 'pointerup', {button: 0, pointerId: 1}); await tick(500);
      };
      const links = () => $$('.pm-link', map).filter(path => !path.getAttribute('class').includes('pm-flowing')).map(path => path.dataset.key);
      const toInfimumLoss = () => links().length > 0 && links().every(key => key.startsWith('link:used-by:infimum-loss'));
      await tap('full-supervision'); await tap('full-supervision');
      assert.equal(host().dataset.mapStart, 'full-supervision');
      assert(toInfimumLoss(), 'opened, its arrows show: ' + links());
      window.Element.prototype.getBoundingClientRect = () => new window.DOMRect(0, 0, 600, 900);
      observers.filter(observer => observer.targets.some(target => target.matches('.pm-stage'))).forEach(observer => observer.run([]));
      await tick(500);
      assert(toInfimumLoss(), 'the stage turned, its arrows show: ' + links());
      emit(map.querySelector('.pm-stage svg'), 'wheel', {deltaX: 0, deltaY: 1}); await tick(100);
      assert(toInfimumLoss(), 'turned and scrolled 1 px, its arrows show: ' + links());
    """, map="load", before=_IN_BOOK + " var observers = []; window.ResizeObserver = class { constructor(run) { this.run = run;"
         " this.targets = []; observers.push(this); } observe(target) { this.targets.push(target); } unobserve() {} disconnect() {} };")


def test_in_the_book_a_part_opened_on_the_map_keeps_its_arrows_once_a_pane_drag_turns_the_stage(example_site: Path) -> None:
    """In the book, two clicks on Full Supervision open it on the map. A drag of the book's panes then turns the stage
    portrait: as the drag settles, the map packs the world again and frames the part again for the turned stage, with
    the book's page left as it was. Scrolled a pixel, and pinched to 0.8 of its size, it keeps its arrows. Scrolled back
    and dragged to landscape again, after the scroll, it keeps them too."""
    run_book(example_site, "roadmap/", r"""
      await styleMap();
      const map = host().querySelector('.bp-dag-stage > .bp-whole-map');
      const tap = async id => {
        const rect = map.querySelector(`.pm-part[data-part="${id}"] rect`);
        emit(rect, 'pointerdown', {button: 0, pointerId: 1}); emit(rect, 'pointerup', {button: 0, pointerId: 1}); await tick(500);
      };
      const links = () => $$('.pm-link', map).filter(path => !path.getAttribute('class').includes('pm-flowing')).map(path => path.dataset.key);
      const toInfimumLoss = () => links().length > 0 && links().every(key => key.startsWith('link:used-by:infimum-loss'));
      const stage = () => observers.filter(observer => observer.targets.some(target => target.matches('.pm-stage'))).forEach(observer => observer.run([]));
      await tap('full-supervision'); await tap('full-supervision');
      assert(toInfimumLoss(), 'opened, its arrows show: ' + links());
      host().classList.add('bp-dag-resizing'); await tick(50);
      window.Element.prototype.getBoundingClientRect = () => new window.DOMRect(0, 0, 600, 900);
      stage(); await tick(50);
      host().classList.remove('bp-dag-resizing'); await tick(500);
      assert.equal(host().dataset.mapStart, 'full-supervision');
      assert(toInfimumLoss(), 'the drag turned the stage, its arrows show: ' + links());
      emit(map.querySelector('.pm-stage svg'), 'wheel', {deltaX: 0, deltaY: 1}); await tick(100);
      assert(toInfimumLoss(), 'turned and scrolled 1 px, its arrows show: ' + links());
      // A pinch to 0.8 of its size, which leaves more than 45% of what the turned stage's framing showed.
      emit(map.querySelector('.pm-stage svg'), 'wheel', {deltaX: 0, deltaY: Math.log(1 / 0.8) / 0.008, ctrlKey: true, clientX: 300,
        clientY: 450}); await tick(100);
      assert(toInfimumLoss(), 'turned and pinched to 0.8, its arrows show: ' + links());
      emit(map.querySelector('.pm-stage svg'), 'wheel', {deltaX: 0, deltaY: -Math.log(1 / 0.8) / 0.008, ctrlKey: true, clientX: 300,
        clientY: 450}); await tick(100);
      host().classList.add('bp-dag-resizing'); await tick(50);
      window.Element.prototype.getBoundingClientRect = () => new window.DOMRect(0, 0, 1200, 800);
      stage(); await tick(50);
      host().classList.remove('bp-dag-resizing'); await tick(500);
      emit(map.querySelector('.pm-stage svg'), 'wheel', {deltaX: 0, deltaY: 1}); await tick(100);
      assert(toInfimumLoss(), 'dragged back to landscape after a move and scrolled, its arrows show: ' + links());
    """, map="load", before=_IN_BOOK + " var observers = []; window.ResizeObserver = class { constructor(run) { this.run = run;"
         " this.targets = []; observers.push(this); } observe(target) { this.targets.push(target); } unobserve() {} disconnect() {} };")


def test_in_the_book_a_part_opened_before_its_file_arrives_keeps_its_arrows(example_site: Path) -> None:
    """In the book, two quick clicks on Full Supervision open it before its file arrives, and the book's page for the
    first click lands first, so the book shows the part on the map while it loads; then the stage turns portrait and
    the book shows it again. Once the file arrives, the map is inside the part, still opened, with its arrows to
    Infimum Loss."""
    shard = "dependencies/map/data/parts/" + project_map.part_file("full-supervision")
    run_book(example_site, "roadmap/", f"const SHARD = {json.dumps(shard)}, PAGE = 'roadmap/full-supervision/index.html';\n" + r"""
      await styleMap();
      const map = host().querySelector('.bp-dag-stage > .bp-whole-map');
      const tap = id => {
        const rect = map.querySelector(`.pm-part[data-part="${id}"] rect`);
        emit(rect, 'pointerdown', {button: 0, pointerId: 1}); emit(rect, 'pointerup', {button: 0, pointerId: 1});
      };
      const links = () => $$('.pm-link', map).filter(path => !path.getAttribute('class').includes('pm-flowing')).map(path => path.dataset.key);
      net.hold(PAGE);
      tap('full-supervision'); await tick(50); tap('full-supervision'); await tick(50);
      net.release(PAGE); await tick(500);
      assert.equal(host().dataset.mapStart, 'full-supervision');
      window.Element.prototype.getBoundingClientRect = () => new window.DOMRect(0, 0, 600, 900);
      observers.filter(observer => observer.targets.some(target => target.matches('.pm-stage'))).forEach(observer => observer.run([]));
      await tick(500);
      net.release(SHARD); await tick(500);
      assert(map.querySelector('.pm-part[data-part="full-supervision"]').getAttribute('class').includes('pm-focus'), 'the map is inside it');
      assert(links().length > 0 && links().every(key => key.startsWith('link:used-by:infimum-loss')), 'opened, its arrows show: ' + links());
    """, map="load", before=_IN_BOOK + " var observers = []; window.ResizeObserver = class { constructor(run) { this.run = run;"
         " this.targets = []; observers.push(this); } observe(target) { this.targets.push(target); } unobserve() {} disconnect() {} };"
         f" net.hold({json.dumps(shard)});")


def test_the_page_names_the_maps_parts_down_to_it_so_a_statement_shows_without_the_search_file(example_site: Path) -> None:
    run_book(example_site, "roadmap/infimum-loss/", r"""
      await styleMap();
      const id = 'infimum-loss/theorems/supervision-recovery';
      assert.equal(host().dataset.mapStart, id);
      assert(host().querySelector(`.bp-whole-map .pm-result.pm-selected[data-result="${id}"]`), 'the map selects the statement');
      const files = JSON.parse(host().getAttribute('data-map-path')).map(([, file]) => 'dependencies/map/data/parts/' + file);
      assert(files.length && files.every(file => net.log.includes(file)), net.log.join());
      assert(!net.log.some(file => file.endsWith('/search.json')), net.log.join());
    """, hash="#theorems-supervision-recovery", map="load", before=_IN_BOOK)


def test_the_books_status_filter_dims_the_other_statuses_on_the_map(example_site: Path) -> None:
    run_book(example_site, "roadmap/infimum-loss/", r"""
      await styleMap();
      const map = host().querySelector('.bp-whole-map'), cards = () => $$('.pm-result', map);
      assert.equal(host().dataset.mapStatuses, undefined); assert.equal(cards().filter(card => card.matches('.pm-dimmed')).length, 0);
      const proved = $$('.bp-dag-filters input[type=checkbox]').find(input => input.value === 'fully_proved');
      proved.checked = false; emit(proved, 'change'); await tick(300);
      assert.equal(host().dataset.mapStatuses, 'can_state planned');
      const dimmed = cards().filter(card => card.matches('.pm-dimmed')).map(card => card.getAttribute('aria-label'));
      assert(dimmed.length && dimmed.every(label => label.endsWith(', fully proved')), dimmed.join('; '));
      assert(cards().filter(card => !card.matches('.pm-dimmed')).every(card => !card.getAttribute('aria-label').endsWith('fully proved')));
    """, map="load", before=_IN_BOOK)
