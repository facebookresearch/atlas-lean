"""Check the multiscale map layout's geometry through the production Node module."""

from __future__ import annotations

from pathlib import Path

from tests.dom_fixture import run_dom

_LAYOUT = Path(__file__).resolve().parents[2] / "autoform_cli/ui/assets/project-map-layout.js"

_HARNESS = r"""
const assert = require('assert');
load(args.layout);
const L = window.AutoformMapLayout, {MIN_W, MIN_H, GAP} = L.constants;
const DESKTOP = {w: 900, h: 780}, PHONE = {w: 390, h: 700}, EPS = 1e-6;
function summary(id, results) {
  return {id, title: 'Part ' + id, results, status: {}, parts: 0, api: [], api_total: 0, imports_total: 0, file: id + '.json'};
}
// A deterministic spread of sizes, like a book's chapters: a few large, many small.
function sizes(count, largest) { return Array.from({length: count}, (_, k) => Math.max(1, Math.round(largest / (1 + k * k / 3)))); }
function inside(inner, outer) {
  return inner.x >= outer.x - EPS && inner.y >= outer.y - EPS &&
    inner.x + inner.w <= outer.x + outer.w + EPS && inner.y + inner.h <= outer.y + outer.h + EPS;
}
function overlap(a, b) {
  return Math.min(a.x + a.w, b.x + b.w) - Math.max(a.x, b.x) > EPS && Math.min(a.y + a.h, b.y + b.h) - Math.max(a.y, b.y) > EPS;
}
function disjoint(boxes) {
  const list = Object.values(boxes);
  list.forEach((a, i) => list.slice(i + 1).forEach(b => assert(!overlap(a, b), JSON.stringify([a, b]))));
}
function readingOrder(boxes) {
  // Rows (or columns) first, then position along them.
  return Object.keys(boxes).sort((p, q) => boxes[p].row - boxes[q].row ||
    (boxes[p].axis === 'columns' ? boxes[p].y - boxes[q].y : boxes[p].x - boxes[q].x));
}
// An axis-aligned segment crosses a box's interior.
function crosses(x1, y1, x2, y2, box) {
  const lo = (a, b) => Math.min(a, b), hi = (a, b) => Math.max(a, b);
  return hi(x1, x2) > box.x + EPS && lo(x1, x2) < box.x + box.w - EPS && hi(y1, y2) > box.y + EPS && lo(y1, y2) < box.y + box.h - EPS;
}
function onBorder(x, y, box) {
  const inX = x >= box.x - EPS && x <= box.x + box.w + EPS, inY = y >= box.y - EPS && y <= box.y + box.h + EPS;
  return (inX && (Math.abs(y - box.y) < EPS || Math.abs(y - box.y - box.h) < EPS)) ||
    (inY && (Math.abs(x - box.x) < EPS || Math.abs(x - box.x - box.w) < EPS));
}
function checkRoutes(routes, boxes) {
  routes.forEach(route => {
    const p = route.points, n = p.length;
    assert(n >= 4 && n % 2 === 0, JSON.stringify(route));
    assert(onBorder(p[0], p[1], boxes[route.from]) && onBorder(p[n - 2], p[n - 1], boxes[route.to]), JSON.stringify(route));
    for (let k = 0; k + 3 < n; k += 2) {
      assert(Math.abs(p[k] - p[k + 2]) < EPS || Math.abs(p[k + 1] - p[k + 3]) < EPS, 'Routes run straight along gaps');
      for (const [id, box] of Object.entries(boxes)) {
        assert(!crosses(p[k], p[k + 1], p[k + 2], p[k + 3], box), route.from + ' -> ' + route.to + ' crosses ' + id);
      }
    }
  });
  // Routes shown at rest between four different boxes never run along one line, or they read as a link between boxes
  // that aren't linked. Routes sharing a box may bundle beside it.
  const resting = routes.filter(route => route.rest), segments = resting.map(route => {
    const p = route.points, out = [];
    for (let k = 0; k + 3 < p.length; k += 2) {
      out.push(Math.abs(p[k] - p[k + 2]) < EPS ? {axis: 'x', at: p[k], lo: Math.min(p[k + 1], p[k + 3]), hi: Math.max(p[k + 1], p[k + 3])}
        : {axis: 'y', at: p[k + 1], lo: Math.min(p[k], p[k + 2]), hi: Math.max(p[k], p[k + 2])});
    }
    return out;
  });
  for (let i = 0; i < resting.length; i++) for (let j = i + 1; j < resting.length; j++) {
    if ([resting[j].from, resting[j].to].some(id => id === resting[i].from || id === resting[i].to)) continue;
    for (const a of segments[i]) for (const b of segments[j]) {
      // Collinear and closer than a lane end to end still reads as one line.
      const shared = a.axis === b.axis && Math.abs(a.at - b.at) < 0.5 && Math.min(a.hi, b.hi) - Math.max(a.lo, b.lo) > -5;
      assert(!shared, [resting[i].from, resting[i].to, 'and', resting[j].from, resting[j].to, 'share', a.axis, '=', a.at.toFixed(1)].join(' '));
    }
  }
}
"""


def _run(body: str) -> None:
    run_dom(_HARNESS + body, args={"layout": str(_LAYOUT)}, timeout=30)


def test_opening_regions_are_readable_on_desktop_and_phone_and_repeatable() -> None:
    _run(r"""
    const regions = sizes(17, 448).map((results, k) => summary('r' + k, results));
    const index = {regions, region_edges: [['r3', 'r0', 4, 2], ['r9', 'r3', 12, 0], ['r16', 'r9', 0, 5]]};
    for (const stage of [DESKTOP, PHONE]) {
      const packed = L.packLevels(index, stage);
      assert.deepEqual(JSON.parse(JSON.stringify(L.packLevels(index, stage))), JSON.parse(JSON.stringify(packed)));
      assert.equal(packed.root.w, stage.w); assert(packed.root.h >= stage.h);
      const boxes = packed.boxes;
      assert.equal(Object.keys(boxes).length, 17);
      for (const box of Object.values(boxes)) {
        assert(inside(box, packed.content));
        assert(box.w >= 0.99 * MIN_W && box.h >= 0.99 * MIN_H, JSON.stringify(box));
      }
      disjoint(boxes);
    }
    // Seventeen readable regions do not fit one phone screen, so the phone's map scrolls down.
    assert(L.packLevels(index, PHONE).root.h > PHONE.h);
    assert.equal(L.packLevels(index, DESKTOP).root.h, DESKTOP.h);
    """)


def test_prerequisites_come_first_and_ties_keep_the_payload_order() -> None:
    _run(r"""
    // d uses c uses b uses a, listed last-first; e and f are unlinked and keep their order.
    const regions = ['d', 'e', 'c', 'f', 'b', 'a'].map(id => summary(id, 40));
    const edges = [['d', 'c', 3, 1], ['c', 'b', 2, 0], ['b', 'a', 0, 4]];
    const order = L.packLevels({regions, region_edges: edges}, DESKTOP).boxes;
    const reading = readingOrder(order);
    const at = id => reading.indexOf(id);
    assert(at('a') < at('b') && at('b') < at('c') && at('c') < at('d'), reading.join());
    assert(at('e') < at('f'), reading.join());
    // A pair linked both ways puts first the side the heavier links rest on.
    const pair = L.dependencyOrder([summary('x', 1), summary('y', 1)].map(s => ({id: s.id, weight: 1})),
      [['x', 'y', 9, 0], ['y', 'x', 1, 0]]);
    assert.deepEqual(pair, ['y', 'x']);
    """)


def test_children_fill_their_parent_without_moving_it() -> None:
    _run(r"""
    const regions = sizes(6, 300).map((results, k) => summary('r' + k, results));
    const packed = L.packLevels({regions, region_edges: []}, DESKTOP), parent = packed.boxes.r0;
    const before = JSON.stringify(parent);
    const children = sizes(12, 60).map((results, k) => summary('r0/c' + k, results));
    const part = {part: summary('r0', 300), children, edges: [['r0/c5', 'r0/c1', 2, 0]],
      results: [{id: 'r0-own-1'}, {id: 'r0-own-2'}]};
    const kids = L.packPart(part, parent, DESKTOP);
    assert.equal(JSON.stringify(parent), before);
    assert.equal(JSON.stringify(L.packPart(part, parent, DESKTOP)), JSON.stringify(kids));
    assert.equal(Object.keys(kids).length, 13);
    // Beside other children, the own-results box keeps a band for its title, and its cards sit below it.
    const own = kids['r0#results'];
    assert(own && own.own && own.band > 0);
    const ownView = L.layoutCommunity(part.results.map(r => ({id: r.id, title: r.id})), [], [], own);
    for (const card of Object.values(ownView.cards)) assert(inside(card, L.contentOf(own)));
    const content = L.contentOf(parent);
    for (const box of Object.values(kids)) { assert(inside(box, content)); assert.equal(box.depth, parent.depth + 1); }
    disjoint(kids);
    // A part holding only results gives them its whole content.
    const leaf = L.packPart({part: summary('r1', 2), children: [], results: [{id: 'a'}, {id: 'b'}]}, packed.boxes.r1, DESKTOP);
    const only = leaf['r1#results'], inner = L.contentOf(packed.boxes.r1);
    assert(only.own && only.x === inner.x && only.y === inner.y && only.w === inner.w && only.h === inner.h);
    """)


def test_a_parts_own_results_take_their_place_in_its_childrens_dependency_order() -> None:
    """The payload files no edge between a part's own results and its children (#884), so the order reads them from the
    part's boundary edges and the chains of parts around their other ends."""
    _run(r"""
    const parent = {x: 0, y: 0, w: 900, h: 600, unit: 1, band: 52, depth: 1};
    const children = ['p/c0', 'p/c1', 'p/c2', 'p/c3'].map(id => summary(id, 5));
    const part = extra => Object.assign({part: summary('p', 25), children, edges: [], results: [{id: 'p/a'}, {id: 'p/b'}]}, extra);
    const order = data => readingOrder(L.packPart(data, parent, DESKTOP));
    // Linked with no child, the own results come first, as they always did.
    assert.deepEqual(order(part({})), ['p#results', 'p/c0', 'p/c1', 'p/c2', 'p/c3']);
    // Using a result deep in c3 and used by one in c0, they come after c3 and before c0; a link to a result outside the
    // part weighs nothing here.
    const outside = [['p/c0/x', 'x', ['p', 'p/c0']], ['p/c3/d/y', 'y', ['p', 'p/c3', 'p/c3/d']], ['q/z', 'z', ['q']]];
    const edges = [['p/a', 'p/c3/d/y', 0, 1], ['p/c0/x', 'p/b', 1, 0], ['p/a', 'q/z', 9, 0]];
    assert.deepEqual(order(part({boundary_edges: edges, outside})), ['p/c1', 'p/c2', 'p/c3', 'p#results', 'p/c0']);
    """)


def test_a_flat_part_with_one_dominant_child_keeps_every_box_in_shape() -> None:
    _run(r"""
    const parent = {x: 0, y: 0, w: 700, h: 190, unit: 0.75, band: 52, depth: 2};
    const children = [summary('big', 7680), summary('mid', 1635)].concat(sizes(30, 400).map((r, k) => summary('s' + k, r)));
    const kids = L.packPart({part: summary('p', 9000), children, edges: []}, parent, DESKTOP);
    const content = L.contentOf(parent);
    for (const box of Object.values(kids)) {
      assert(inside(box, content));
      assert(box.w > 0 && box.h > 0 && Math.max(box.w / box.h, box.h / box.w) < 8, JSON.stringify(box));
    }
    disjoint(kids);
    """)


def test_every_part_at_every_depth_keeps_room_for_what_it_holds() -> None:
    _run(r"""
    // A deep, skewed library: wide and flat parents, one dominant child each, results at every depth.
    let seq = 0;
    function make(id, depth) {
      const count = depth >= 6 ? 0 : [12, 9, 7, 5, 4, 3][depth];
      const children = Array.from({length: count}, (_, k) => make(id + '/' + k, depth + 1));
      const own = depth >= 6 || seq++ % 3 === 0 ? Array.from({length: 1 + (seq % 9)}, (_, k) => ({id: id + '#' + k, title: 'r'})) : [];
      const results = own.length + children.reduce((total, child) => total + child.summary.results, 0);
      const edges = children.slice(1).map((child, k) => [child.summary.id, children[k].summary.id, 1, 0]);
      const resultEdges = own.slice(1).map((row, k) => [row.id, own[k].id, 1, 0]);
      return {summary: summary(id, results), data: {part: summary(id, results), children: children.map(c => c.summary),
        edges, results: own, result_edges: resultEdges, boundary_edges: []}, children};
    }
    const regions = Array.from({length: 5}, (_, k) => make('r' + k, 1));
    for (const stage of [DESKTOP, PHONE]) {
      const top = L.packLevels({regions: regions.map(r => r.summary), region_edges: []}, stage);
      const queue = regions.map(r => [r, top.boxes[r.summary.id]]);
      let parts = 0, cards = 0;
      while (queue.length) {
        const [node, box] = queue.shift();
        const content = L.contentOf(box);
        assert(content.w > 0 && content.h > 0, node.summary.id + ' ' + JSON.stringify(box));
        // Fitted to the stage, a part always shows its own label.
        assert(L.placeLabels({[node.summary.id]: box}, L.fitCamera(box, stage), stage).length === 1, node.summary.id);
        const kids = L.packPart(node.data, box, stage);
        const own = kids[node.summary.id + '#results'];
        if (own) {
          assert(own.w > 0 && own.h > 0);
          const view = L.layoutCommunity(node.data.results, node.data.result_edges, [], own);
          for (const row of node.data.results) { const card = view.cards[row.id]; assert(card.w > 0 && card.h > 0 && inside(card, own)); cards++; }
        }
        node.children.forEach(child => queue.push([child, kids[child.summary.id]]));
        parts++;
      }
      assert(parts > 1000 && cards > 1000, parts + ' ' + cards);
    }
    """)


def test_routes_run_only_through_gaps_and_merge_both_directions() -> None:
    _run(r"""
    const axes = new Set();
    for (const parent of [{x: 0, y: 0, w: 900, h: 780, unit: 1, band: 52, depth: 1},
                          {x: 0, y: 0, w: 1400, h: 260, unit: 1, band: 52, depth: 1}]) {
      const children = sizes(14, 90).map((results, k) => summary('c' + k, results));
      const edges = [];
      for (let k = 1; k < 14; k++) edges.push(['c' + k, 'c' + ((k * 5) % k), k % 3, 1]);
      edges.push(['c2', 'c9', 3, 0], ['c9', 'c2', 1, 0], ['c13', 'c0', 0, 1], ['c4', 'c11', 2, 2]);
      const kids = L.packPart({part: summary('p', 1000), children, edges}, parent, DESKTOP);
      const content = L.contentOf(parent), routes = L.bundleEdges(kids, edges, content);
      checkRoutes(routes, kids);
      axes.add(Object.values(kids)[0].axis);
      // No route runs through the parent's band, above its content.
      for (const route of routes) for (let k = 1; k < route.points.length; k += 2) assert(route.points[k] >= content.y - EPS, JSON.stringify(route));
      const pairs = new Set(edges.filter(e => e[0] !== e[1]).map(e => [e[0], e[1]].sort().join()));
      assert.equal(routes.length, pairs.size);
      // c2 uses c9 three times and c9 uses c2 once: one route, from c9 to its heavier user.
      const both = routes.find(r => [r.from, r.to].sort().join() === 'c2,c9');
      assert(both.both && both.from === 'c9' && both.to === 'c2', JSON.stringify(both));
      assert.deepEqual(both.weights, [3, 0, 1, 0]);
      // In a small set every linked box has a route on the map at rest.
      for (const id of Object.keys(kids)) {
        const mine = routes.filter(r => r.from === id || r.to === id);
        if (mine.length) assert(mine.some(r => r.rest), id);
      }
      assert(routes.filter(r => r.rest).length <= Math.round(14 * 0.8));
    }
    assert(axes.has('rows') && axes.has('columns'), [...axes].join());
    // P sits right above Q across a corridor. P's route to T leaves through P's bottom and U's route to Q enters Q's top,
    // each through the middle of its face: one x for both would draw a line from P to Q, which aren't linked.
    const box = (x, row) => ({x, y: row ? 140 : 0, w: 100, h: 100, unit: 1, row, axis: 'rows', band: 0, pad: 0});
    const facing = {U: box(0, 0), P: box(120, 0), Q: box(120, 1), T: box(240, 1)};
    checkRoutes(L.bundleEdges(facing, [['T', 'P', 1, 0], ['Q', 'U', 1, 0]], {x: 0, y: 0, w: 340, h: 240, margin: 12}), facing);
    // A dense island shows only its central routes at rest; the others wait for their parts.
    const island = sizes(40, 60).map((results, k) => summary('i' + k, results)), links = [];
    for (let a = 0; a < 40; a++) for (let b = 0; b < a; b += 3) links.push(['i' + a, 'i' + b, 1 + (a + b) % 4, 1]);
    const room = {x: 0, y: 0, w: 900, h: 780, unit: 1, band: 52, depth: 1};
    const packed40 = L.packPart({part: summary('island', 2000), children: island, edges: links}, room, DESKTOP);
    const dense = L.bundleEdges(packed40, links, L.contentOf(room));
    checkRoutes(dense, packed40);
    const resting = dense.filter(r => r.rest);
    assert(resting.length >= 10 && resting.length <= 18, resting.length);
    assert(Math.min(...resting.map(r => r.weight)) >= Math.max(...dense.filter(r => !r.rest).map(r => r.weight)) - 4);
    """)


def test_result_view_puts_prerequisites_above_and_hides_implied_links() -> None:
    _run(r"""
    const results = ['c', 'b', 'a', 'd', 'e', 'f'].map(id => ({id, title: id}));
    // c uses b uses a, c also uses a directly; d and e use each other; f stands alone.
    const edges = [['c', 'b', 1, 0], ['b', 'a', 1, 0], ['c', 'a', 1, 0], ['d', 'e', 1, 0], ['e', 'd', 0, 1]];
    const box = {x: 10, y: 20, w: 520, h: 600, unit: 1};
    const view = L.layoutCommunity(results, edges, [['c', 'elsewhere', 1, 0], ['outside', 'a', 0, 1]], box);
    const cards = view.cards;
    assert.equal(Object.keys(cards).length, 6);
    for (const card of Object.values(cards)) assert(inside(card, box));
    disjoint(cards);
    assert(!view.fold && cards.a.row < cards.b.row && cards.b.row < cards.c.row);
    assert.equal(cards.d.row, cards.e.row);
    const drawn = view.routes.map(r => [r.from, r.to].sort().join()), hidden = view.implied.map(r => [r.from, r.to].sort().join());
    assert(drawn.includes('a,b') && drawn.includes('b,c') && drawn.includes('d,e') && !drawn.includes('a,c'), drawn.join(' '));
    assert.deepEqual(hidden, ['a,c']);
    checkRoutes(view.routes, cards);
    assert.deepEqual(JSON.parse(JSON.stringify(view.stubs)), {c: {uses: 1, usedBy: 0}, a: {uses: 0, usedBy: 1}});
    // A long chain in a wide, short box flows into rows like text, still in reading order.
    const chain = Array.from({length: 20}, (_, k) => ({id: 'n' + k, title: 'n' + k}));
    const links = chain.slice(1).map((node, k) => [node.id, 'n' + k, 1, 0]);
    const wide = L.layoutCommunity(chain, links, [], {x: 0, y: 0, w: 1600, h: 300, unit: 1});
    assert(wide.fold);
    const order = Object.keys(wide.cards).sort((p, q) => wide.cards[p].row - wide.cards[q].row || wide.cards[p].x - wide.cards[q].x);
    assert.deepEqual(order, chain.map(node => node.id));
    checkRoutes(wide.routes, wide.cards);
    """)


def test_implied_links_are_routed_when_first_read() -> None:
    _run(r"""
    const results = ['c', 'b', 'a'].map(id => ({id, title: id}));
    const edges = [['c', 'b', 1, 0], ['b', 'a', 1, 0], ['c', 'a', 1, 0]];
    const view = L.layoutCommunity(results, edges, [], {x: 0, y: 0, w: 520, h: 600, unit: 1});
    // The view holds what a draw reads, and none of the layout's scratch state.
    assert.deepEqual(Object.keys(view).sort(), ['cards', 'fold', 'implied', 'impliedLinks', 'routes', 'stubs']);
    assert.deepEqual(view.impliedLinks, [['c', 'a', 1, 0]]);
    // A draw reads them only around a selected result, so laying out a part routes none of them:
    // a card dropped before the first read takes its implied link with it.
    const early = L.layoutCommunity(results, edges, [], {x: 0, y: 0, w: 520, h: 600, unit: 1});
    delete early.cards.a;
    assert.deepEqual(early.implied, []);
    const implied = view.implied;
    assert.strictEqual(view.implied, implied, 'routed once');
    assert.deepEqual(implied.map(r => [r.from, r.to].sort().join()), ['a,c']);
    checkRoutes(implied, view.cards);
    """)


def test_only_statement_links_imply_a_statement_link() -> None:
    # #884: a link used only in a proof says nothing about what a statement needs, so it never hides a statement link.
    _run(r"""
    const box = {x: 0, y: 0, w: 1300, h: 800, unit: 1};
    const lay = (ids, edges) => L.layoutCommunity(ids.map(id => ({id, title: id})), edges, [], box);
    const drawn = view => view.routes.map(r => r.to + ' uses ' + r.from).sort();
    const left = view => view.impliedLinks.map(e => e[0] + ' uses ' + e[1]).sort();
    // c uses b only in its proof and b uses a, so c's statement still needs a link to a.
    let view = lay(['c', 'b', 'a'], [['c', 'b', 0, 1], ['b', 'a', 1, 0], ['c', 'a', 1, 0]]);
    assert.deepEqual(drawn(view), ['b uses a', 'c uses a', 'c uses b']);
    assert.deepEqual(left(view), []);
    // A link used only in proofs is implied by any chain.
    view = lay(['c', 'b', 'a'], [['c', 'b', 1, 0], ['b', 'a', 1, 0], ['c', 'a', 0, 1]]);
    assert.deepEqual(drawn(view), ['b uses a', 'c uses b']);
    assert.deepEqual(left(view), ['c uses a']);
    // ATLAS's Horn satisfiability folder: Horn formula's three statement links all show, as in its local graph. Only
    // proof links are left out.
    const horn = ['is-horn', 'body-in', 'derive', 'close', 'least-model', 'least-model-le', 'satisfies-least-model-iff',
      'horn-sat', 'horn-sat-eq-true-iff'];
    const S = 'satisfies-least-model-iff', T = 'horn-sat-eq-true-iff', LE = 'least-model-le';
    view = lay(horn, [['derive', 'body-in', 1, 0], [LE, 'body-in', 0, 1], [S, 'body-in', 0, 1], ['least-model', 'close', 1, 0],
      [LE, 'close', 0, 1], [S, 'close', 0, 1], ['close', 'derive', 1, 0], [LE, 'derive', 0, 1], [S, 'derive', 0, 1],
      [T, 'horn-sat', 1, 0], [T, 'is-horn', 1, 0], [LE, 'is-horn', 1, 0], [S, 'is-horn', 1, 0], ['horn-sat', 'least-model', 1, 0],
      [T, 'least-model', 0, 1], [LE, 'least-model', 1, 0], [S, 'least-model', 1, 0], [S, LE, 0, 1], [T, S, 0, 1]]);
    assert.deepEqual(drawn(view).filter(link => link.endsWith(' uses is-horn')), [T + ' uses is-horn', LE + ' uses is-horn', S + ' uses is-horn']);
    assert.equal(view.routes.length, 12);
    assert.deepEqual(left(view), [LE + ' uses body-in', LE + ' uses close', LE + ' uses derive', S + ' uses body-in', S + ' uses close',
      S + ' uses derive', T + ' uses least-model'].sort());
    assert(view.impliedLinks.every(edge => !edge[2]), 'only proof links are left out');
    checkRoutes(view.routes, view.cards);
    """)


def test_labels_appear_only_where_they_fit() -> None:
    _run(r"""
    const regions = sizes(5, 400).map((results, k) => summary('r' + k, results));
    const packed = L.packLevels({regions, region_edges: []}, DESKTOP);
    const opening = L.placeLabels(packed.boxes, {x: 0, y: 0, z: 1}, DESKTOP);
    assert.equal(opening.length, 5);
    const children = sizes(8, 40).map((results, k) => summary('r0/c' + k, results));
    const kids = L.packPart({part: summary('r0', 400), children, edges: []}, packed.boxes.r0, DESKTOP);
    const far = L.placeLabels(kids, {x: 0, y: 0, z: 1}, DESKTOP);
    const near = L.placeLabels(kids, L.fitCamera(L.contentOf(packed.boxes.r0), DESKTOP), DESKTOP);
    const full = labels => labels.filter(label => !label.compact).length;
    assert(full(near) > full(far));
    for (const label of near) {
      const box = kids[label.id], camera = L.fitCamera(L.contentOf(packed.boxes.r0), DESKTOP);
      const left = (box.x - camera.x) * camera.z, top = (box.y - camera.y) * camera.z;
      assert(label.x >= left - EPS && label.y >= top - EPS && label.x + label.w <= left + box.w * camera.z + EPS);
      assert(label.w >= 0.9 * MIN_W - 2 * 12 * box.unit * camera.z - EPS);
    }
    // A box too narrow for a full label but at least 60 px wide still gets a compact one.
    const narrow = {x: 0, y: 0, w: 100, h: 90, unit: 1, band: 52, pad: 12, depth: 2};
    const [named] = L.placeLabels({narrow}, {x: 0, y: 0, z: 1}, DESKTOP);
    assert(named && named.compact && named.detail === 'title', JSON.stringify(named));
    assert.equal(L.placeLabels({tiny: Object.assign({}, narrow, {w: 50})}, {x: 0, y: 0, z: 1}, DESKTOP).length, 0);
    // A parent's overlay title covers the top of its content: a child's label moves below it, or
    // goes when its box has no room there, so no two labels overlap.
    const thin = {x: 0, y: 0, w: 300, h: 120, unit: 1, band: 10, pad: 4, depth: 1, parent: null};
    const tall = {x: 10, y: 14, w: 120, h: 96, unit: 1, band: 22, pad: 4, depth: 2, parent: 'thin'};
    const flat = {x: 140, y: 14, w: 120, h: 30, unit: 1, band: 22, pad: 4, depth: 2, parent: 'thin'};
    const stack = L.placeLabels({thin, tall, flat}, {x: 0, y: 0, z: 1}, DESKTOP);
    const cover = stack.find(label => label.id === 'thin'), moved = stack.find(label => label.id === 'tall');
    assert(cover && cover.overlay && moved && moved.overlay && !stack.some(label => label.id === 'flat'), JSON.stringify(stack));
    assert(moved.y >= cover.y + cover.band - EPS && moved.y + moved.band <= tall.y + tall.h + EPS);
    // A box running above the stage's top, here under a 40 px pinned title, keeps its title just
    // below it while the box has room; a child's title there moves below that one.
    const pinned = Object.assign({top: 40}, DESKTOP), still = {x: 0, y: 0, z: 1};
    const scrolled = {x: 0, y: -200, w: 400, h: 500, unit: 1, band: 52, pad: 12, depth: 1, parent: null};
    const inner = {x: 20, y: -150, w: 200, h: 300, unit: 1, band: 52, pad: 12, depth: 2, parent: 'scrolled'};
    const [held, beneath] = L.placeLabels({scrolled, inner}, still, pinned);
    assert(held.id === 'scrolled' && held.y === 40 && held.overlay && held.lines === 1, JSON.stringify(held));
    assert(beneath.id === 'inner' && beneath.y >= held.y + held.band - EPS && beneath.y + beneath.band <= inner.y + inner.h + EPS, JSON.stringify(beneath));
    assert(!beneath.held, 'a title moved below another one is an ordinary overlay');
    assert.equal(L.placeLabels({ending: Object.assign({}, scrolled, {h: 260})}, still, pinned).length, 0);
    // A held title keeps its band's height and its results line while its box has room, so the page draws it as in its
    // band, and gives them up as the box leaves.
    assert(held.band === 52 && held.detail === 'meta', JSON.stringify(held));
    const going = L.placeLabels({going: Object.assign({}, scrolled, {h: 290})}, still, pinned)[0];
    assert(going.y === 40 && Math.abs(going.band - 50) < EPS && going.held && going.detail === 'meta', JSON.stringify(going));
    const leaving = L.placeLabels({leaving: Object.assign({}, scrolled, {h: 280})}, still, pinned)[0];
    assert(leaving.held && Math.abs(leaving.band - 40) < EPS && leaving.detail === 'title', JSON.stringify(leaving));
    assert.equal(L.placeLabels({scrolled}, still, DESKTOP)[0].y, 0);
    // A box around the stage's centre holds the view, which the trail and the pin name: its title scrolls away as before,
    // and the children in its top row keep their own bands.
    const view = {x: -50, y: -300, w: 1000, h: 1200, unit: 1, band: 52, pad: 12, depth: 1, parent: null};
    const row = {x: 20, y: 60, w: 300, h: 200, unit: 1, band: 52, pad: 12, depth: 2, parent: 'view'};
    const [away, kept] = L.placeLabels({view, row}, still, pinned);
    assert(away.y < 0 && kept.y === 60 && !kept.overlay, JSON.stringify([away, kept]));
    // The pinned part and the parts around it are named in the pin, so their titles are not held even when they end above
    // the centre, as a one-row part does when a result in it arrives; a part beside it keeps its title.
    const region = {x: 0, y: -300, w: 900, h: 550, unit: 1, band: 52, pad: 12, depth: 1, parent: null};
    const small = {x: 20, y: -250, w: 400, h: 300, unit: 1, band: 52, pad: 12, depth: 2, parent: 'region'};
    const beside = {x: 440, y: -250, w: 400, h: 400, unit: 1, band: 52, pad: 12, depth: 2, parent: 'region'};
    const unheld = L.placeLabels({region, small, beside}, still, Object.assign({pinned: 'small'}, pinned));
    assert.deepEqual(unheld.filter(label => label.y >= 40).map(label => label.id), ['beside'], JSON.stringify(unheld));
    // Held titles nested three deep stack in order, none over another.
    const outer = {x: 0, y: -400, w: 300, h: 900, unit: 1, band: 52, pad: 12, depth: 1, parent: null};
    const middle = {x: 10, y: -300, w: 280, h: 700, unit: 1, band: 52, pad: 12, depth: 2, parent: 'outer'};
    const inmost = {x: 20, y: -200, w: 260, h: 500, unit: 1, band: 52, pad: 12, depth: 3, parent: 'middle'};
    const tower = L.placeLabels({outer, middle, inmost}, still, pinned).map(label => label.y);
    assert(tower[0] === 40 && tower[1] >= tower[0] + 32 - EPS && tower[2] >= tower[1] + 32 - EPS, JSON.stringify(tower));
    // A closed tile shows nothing inside, so its title wraps down it: as many lines as fit above its
    // padding, with the details after them. An open box keeps its title in its band.
    const end = (label, lines) => label.baseline + (label.compact ? 4 + (lines - 1) * L.constants.COMPACT_LINE
      : 5 + (lines - 1) * L.constants.LINE + (label.detail === 'meta' ? 18 : 0));
    const tile = {x: 0, y: 0, w: 120, h: 300, unit: 1, band: 52, pad: 12, depth: 1, parent: null};
    // However deep its band, a tile leaves room for the one line of details the page draws.
    const wide = Object.assign({}, tile, {w: 200, h: 200}), deep = Object.assign({}, tile, {w: 200, h: 400, band: 130});
    for (const box of [tile, wide, deep]) {
      const [open] = L.placeLabels({box}, {x: 0, y: 0, z: 1}, DESKTOP), [shut] = L.placeLabels({box}, {x: 0, y: 0, z: 1}, DESKTOP, {box: true});
      assert(open.lines === 1 && shut.lines > 5, JSON.stringify(shut));
      assert(end(shut, shut.lines) <= box.h - box.pad + EPS && end(shut, shut.lines + 1) > box.h - box.pad, JSON.stringify(shut));
    }
    const [, below] = L.placeLabels({thin, tall}, {x: 0, y: 0, z: 1}, DESKTOP, {tall: true});
    assert(below.y >= cover.y + cover.band - EPS && below.lines > 1 && end(below, below.lines) <= tall.y + tall.h - tall.pad + EPS, JSON.stringify(below));
    // Opening a crowded part comes closer than its fit, at most twice, until most children are labelled.
    const crowd = Array.from({length: 60}, (_, k) => summary('r1/c' + k, 10 + k % 7));
    const many = L.packPart({part: summary('r1', 300), children: crowd, edges: []}, packed.boxes.r1, DESKTOP);
    const fit = L.fitCamera(L.contentOf(packed.boxes.r1), DESKTOP), focus = L.focusCamera(packed.boxes.r1, many, DESKTOP);
    assert(focus.z >= fit.z - EPS && focus.z <= 2 * fit.z + EPS);
    assert(full(L.placeLabels(many, focus, DESKTOP)) > full(L.placeLabels(many, fit, DESKTOP)));
    // A part whose children are readable at its fit opens fitted.
    assert.deepEqual(L.focusCamera(packed.boxes.r0, kids, DESKTOP), L.fitCamera(L.contentOf(packed.boxes.r0), DESKTOP));
    // Given the cards of the part's own results, it comes no closer than keeps one of them whole on the stage. A card
    // whole at the closer camera leaves it as it was; otherwise it comes as close as the nearest card allows, or opens
    // fitted.
    const content = L.contentOf(packed.boxes.r1), pad = (content.x - focus.x) * focus.z;
    const whole = (card, camera) => card.x >= camera.x - EPS && card.y >= camera.y - EPS &&
      (card.x + card.w - camera.x) * camera.z <= DESKTOP.w + EPS && (card.y + card.h - camera.y) * camera.z <= DESKTOP.h + EPS;
    const card = (right, y) => ({x: right - 20, y, w: 20, h: 10});
    const topLeft = card(content.x + 20, content.y), bottomRight = card(content.x + content.w, content.y + content.h - 10);
    const between = (fit.z + focus.z) / 2, midway = card(content.x + (DESKTOP.w - pad) / between, content.y);
    assert(focus.z > fit.z + EPS && whole(topLeft, focus) && !whole(bottomRight, focus) && !whole(midway, focus));
    assert.deepEqual(L.focusCamera(packed.boxes.r1, many, DESKTOP, [bottomRight, topLeft]), focus);
    const capped = L.focusCamera(packed.boxes.r1, many, DESKTOP, [bottomRight, midway]);
    assert(Math.abs(capped.z - between) < EPS && whole(midway, capped), JSON.stringify(capped));
    assert.deepEqual(L.focusCamera(packed.boxes.r1, many, DESKTOP, [bottomRight]), fit);
    """)


def test_an_old_address_resolves_through_moved_then_its_group_then_its_nearest_known_part() -> None:
    _run(r"""
    const moved = {folders: {'A/old': 'A/new', 'B': 'C/b'}, pages: {'A/old/p': 'A/elsewhere/q', 'D/x': 'D/y'}};
    // A page's own entry comes first; otherwise it goes with the nearest folder above it that moved.
    assert.strictEqual(L.movedId(moved, 'A/old/p', true), 'A/elsewhere/q');
    assert.strictEqual(L.movedId(moved, 'A/old/r', true), 'A/new/r');
    assert.strictEqual(L.movedId(moved, 'A/old/sub/r', true), 'A/new/sub/r');
    assert.strictEqual(L.movedId(moved, 'B/s/t', true), 'C/b/s/t');
    // A folder's own entry, then the folders above it; pages never rename a folder.
    assert.strictEqual(L.movedId(moved, 'A/old', false), 'A/new');
    assert.strictEqual(L.movedId(moved, 'A/old/sub', false), 'A/new/sub');
    assert.strictEqual(L.movedId(moved, 'D/x', false), null);
    // Nothing names it, nothing moved, or "moved" is not the map's: null.
    assert.strictEqual(L.movedId(moved, 'E/z', true), null);
    assert.strictEqual(L.movedId(undefined, 'A/old/p', true), null);
    assert.strictEqual(L.movedId({folders: ['A/old']}, 'A/old/p', true), null);
    assert.strictEqual(L.movedId({pages: {'A/old/p': 7}}, 'A/old/p', true), null);
    // A part: known as it is, then where it went, then the part that held a made-up group, then the nearest known part.
    const known = new Set(['A', 'A/new', 'A/new/sub', 'C', 'C/b']), isKnown = id => known.has(id);
    assert.strictEqual(L.livePart(moved, 'A/new', isKnown), 'A/new');
    assert.strictEqual(L.livePart(moved, 'A/old/sub', isKnown), 'A/new/sub');
    assert.strictEqual(L.livePart(moved, 'A/old/gone', isKnown), 'A/new');
    assert.strictEqual(L.livePart(moved, 'A/new/~3', isKnown), 'A/new');
    assert.strictEqual(L.livePart(moved, 'A/~12', isKnown), 'A');
    assert.strictEqual(L.livePart(moved, 'B/~2', isKnown), 'C/b');
    assert.strictEqual(L.livePart(null, 'A/lost/deeper', isKnown), 'A');
    assert.strictEqual(L.livePart(moved, 'Nowhere/at/all', isKnown), null);
    // A folder moves by whole path segments: a sibling whose name only starts like it does not move with it.
    assert.strictEqual(L.movedId(moved, 'A/oldish/p', true), null);
    assert.strictEqual(L.livePart(moved, 'A/oldish', isKnown), 'A');
    // Names an Object has of its own, such as __proto__ or constructor, count only as an entry of "moved" itself.
    assert.strictEqual(L.movedId({folders: {}, pages: {}}, '__proto__', true), null);
    assert.strictEqual(L.movedId({folders: {}, pages: {}}, 'constructor', false), null);
    assert.strictEqual(L.movedId({folders: {}}, 'constructor/toString', true), null);
    assert.strictEqual(L.movedId(JSON.parse('{"pages": {"__proto__": "A/new"}}'), '__proto__', true), 'A/new');
    """)
