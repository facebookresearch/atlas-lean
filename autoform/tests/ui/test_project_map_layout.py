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
function crosses(x1, y1, x2, y2, box, e = EPS) {
  const lo = (a, b) => Math.min(a, b), hi = (a, b) => Math.max(a, b);
  return hi(x1, x2) > box.x + e && lo(x1, x2) < box.x + box.w - e && hi(y1, y2) > box.y + e && lo(y1, y2) < box.y + box.h - e;
}
function onBorder(x, y, box, e = EPS) {
  const inX = x >= box.x - e && x <= box.x + box.w + e, inY = y >= box.y - e && y <= box.y + box.h + e;
  return (inX && (Math.abs(y - box.y) < e || Math.abs(y - box.y - box.h) < e)) ||
    (inY && (Math.abs(x - box.x) < e || Math.abs(x - box.x - box.w) < e));
}
// A route's legs, each as the coordinate it keeps ('x' for an upright leg), its value and its span along the other.
function legs(route, e) {
  const p = route.points, out = [];
  for (let k = 0; k + 3 < p.length; k += 2) {
    out.push(Math.abs(p[k] - p[k + 2]) < e ? {axis: 'x', at: p[k], lo: Math.min(p[k + 1], p[k + 3]), hi: Math.max(p[k + 1], p[k + 3])}
      : {axis: 'y', at: p[k + 1], lo: Math.min(p[k], p[k + 2]), hi: Math.max(p[k], p[k + 2])});
  }
  return out;
}
// Lengths in pixels at the part's fit, where a pixel is `unit`.
function checkRoutes(routes, boxes, unit = 1) {
  const e = EPS * unit;
  routes.forEach(route => {
    const p = route.points, n = p.length;
    assert(n >= 4 && n % 2 === 0, JSON.stringify(route));
    assert(onBorder(p[0], p[1], boxes[route.from], e) && onBorder(p[n - 2], p[n - 1], boxes[route.to], e), JSON.stringify(route));
    for (let k = 0; k + 3 < n; k += 2) {
      assert(Math.abs(p[k] - p[k + 2]) < e || Math.abs(p[k + 1] - p[k + 3]) < e, 'Routes run straight along gaps');
      for (const [id, box] of Object.entries(boxes)) {
        assert(!crosses(p[k], p[k + 1], p[k + 2], p[k + 3], box, e), route.from + ' -> ' + route.to + ' crosses ' + id);
      }
    }
  });
  // Routes shown at rest between four different boxes never run along one line, or they read as a link between boxes
  // that aren't linked. Routes sharing a box may bundle beside it.
  const resting = routes.filter(route => route.rest), segments = resting.map(route => legs(route, e));
  for (let i = 0; i < resting.length; i++) for (let j = i + 1; j < resting.length; j++) {
    if ([resting[j].from, resting[j].to].some(id => id === resting[i].from || id === resting[i].to)) continue;
    for (const a of segments[i]) for (const b of segments[j]) {
      // Collinear and closer than a lane end to end still reads as one line.
      const shared = a.axis === b.axis && Math.abs(a.at - b.at) < 0.5 * unit && Math.min(a.hi, b.hi) - Math.max(a.lo, b.lo) > -5 * unit;
      assert(!shared, [resting[i].from, resting[i].to, 'and', resting[j].from, resting[j].to, 'share', a.axis, '=', a.at.toFixed(1)].join(' '));
    }
  }
}
// A part's links at rest are 1 to 3 pixels wide by weight, and where two between four different boxes run along one
// axis, closer than a lane end to end, a pixel shows between their strokes: side by side they would read as one band,
// on one line as a link that isn't there. The strokes keep their widths in pixels at any zoom (the camera's) as their
// lanes close up, so the map draws them from boxes.$routeZoom: the least zoom where none crowd, and never past the
// part's fit, where a pixel is `unit`.
function checkStrokes(boxes, unit = 1) {
  const routes = boxes.$routes, zoom = boxes.$routeZoom;
  const most = routes.reduce((top, route) => Math.max(top, route.weight), 1), all = routes.map(route => legs(route, EPS * unit));
  for (const route of routes) assert(Math.abs(route.width - 1 - 2 * Math.sqrt(route.weight / most)) < EPS, JSON.stringify(route));
  const crowding = z => {
    for (let i = 0; i < routes.length; i++) for (let j = i + 1; j < routes.length; j++) {
      const p = routes[i], q = routes[j];
      if ([q.from, q.to].some(id => id === p.from || id === p.to)) continue;
      for (const a of all[i]) for (const b of all[j]) {
        if (a.axis === b.axis && Math.abs(a.at - b.at) * z - (p.width + q.width) / 2 < 1 &&
            (Math.max(a.lo, b.lo) - Math.min(a.hi, b.hi)) * z < 5) return [p.from, p.to, 'and', q.from, q.to, 'crowd', a.axis, '=', a.at.toFixed(1)].join(' ');
      }
    }
    return null;
  };
  assert(zoom >= 0 && zoom * unit <= 1 + EPS, 'the links wait past the fit, for ' + zoom * unit + ' of it');
  const crowded = crowding(zoom * (1 + EPS));
  assert(!crowded, crowded);
  assert(zoom === 0 || crowding(zoom * 0.99), 'the links wait longer than they need, for ' + zoom * unit + ' of the fit');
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
    const layered = new Map();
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
        // Its children, in layers or strips, never overlap and stay in its content; its links at rest stay in its box,
        // run through the gaps and keep their strokes apart, at its fit.
        disjoint(kids);
        for (const kid of Object.values(kids)) assert(inside(kid, content), node.summary.id);
        for (const route of kids.$routes || []) {
          for (let k = 0; k < route.points.length; k += 2) assert(inside({x: route.points[k], y: route.points[k + 1], w: 0, h: 0}, box), node.summary.id);
        }
        if (kids.$routes && kids.$routes.length) {
          const unit = Object.values(kids)[0].unit;
          checkRoutes(kids.$routes, kids, unit);
          checkStrokes(kids, unit);
        }
        if (Object.values(kids).some(kid => kid.layer !== undefined)) layered.set(stage, (layered.get(stage) || 0) + 1);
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
    // Each part's children are chained, so many of them form layers, on a phone too.
    assert(layered.get(DESKTOP) > 400 && layered.get(PHONE) > 15, JSON.stringify([...layered.values()]));
    """)


def test_routes_run_only_through_gaps_and_merge_both_directions() -> None:
    _run(r"""
    const inOrder = (list, edges) => L.dependencyOrder(list.map(c => ({id: c.id})), edges).map(id => list.find(c => c.id === id));
    const axes = new Set();
    for (const parent of [{x: 0, y: 0, w: 900, h: 780, unit: 1, band: 52, depth: 1},
                          {x: 0, y: 0, w: 1400, h: 260, unit: 1, band: 52, depth: 1}]) {
      const children = sizes(14, 90).map((results, k) => summary('c' + k, results));
      const edges = [];
      for (let k = 1; k < 14; k++) edges.push(['c' + k, 'c' + ((k * 5) % k), k % 3, 1]);
      edges.push(['c2', 'c9', 3, 0], ['c9', 'c2', 1, 0], ['c13', 'c0', 0, 1], ['c4', 'c11', 2, 2]);
      // Packed as strips in the links' order, as a part's children were before links laid them out in layers, so both
      // axes are routed.
      const kids = L.packPart({part: summary('p', 1000), children: inOrder(children, edges), edges: []}, parent, DESKTOP);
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
    const packed40 = L.packPart({part: summary('island', 2000), children: inOrder(island, links), edges: []}, room, DESKTOP);
    const dense = L.bundleEdges(packed40, links, L.contentOf(room));
    checkRoutes(dense, packed40);
    const resting = dense.filter(r => r.rest);
    assert(resting.length >= 10 && resting.length <= 18, resting.length);
    assert(Math.min(...resting.map(r => r.weight)) >= Math.max(...dense.filter(r => !r.rest).map(r => r.weight)) - 4);
    """)


def test_a_parts_children_keep_the_heaviest_links_as_a_dag() -> None:
    """Children are linked so densely that every link drawn would join nearly every pair, so the weights choose."""
    _run(r"""
    const ids = ['a', 'b', 'c', 'd', 'e', 'f'];
    const keys = edges => edges.map(e => e[1] + '>' + e[0]).sort();
    // f uses five others: it keeps the three it uses most, each at least a quarter of its heaviest (a: 40, b: 12,
    // c: 10), not d (10, the fourth) nor e (1); and of a, b and c, b falls under a quarter once a weighs 60.
    assert.deepEqual(keys(L.partDag(ids, [['f', 'a', 30, 10], ['f', 'b', 12, 0], ['f', 'c', 10, 0], ['f', 'd', 9, 1],
      ['f', 'e', 1, 0]])), ['a>f', 'b>f', 'c>f']);
    assert.deepEqual(keys(L.partDag(ids, [['f', 'a', 60, 0], ['f', 'b', 14, 0], ['f', 'c', 15, 0]])), ['a>f', 'c>f']);
    // A pair linked both ways keeps its heavier side, and a link two others imply goes.
    assert.deepEqual(keys(L.partDag(ids, [['b', 'a', 9, 0], ['a', 'b', 2, 0], ['c', 'b', 5, 0], ['c', 'a', 4, 1]])),
      ['a>b', 'b>c']);
    // A cycle loses its lightest link; the result names each link once, as [user, used, statement, proof].
    const cycle = L.partDag(ids, [['b', 'a', 5, 0], ['c', 'b', 4, 0], ['a', 'c', 0, 2], ['c', 'a', 1, 0], ['b', 'a', 1, 1]]);
    assert.deepEqual(keys(cycle), ['a>b', 'b>c']);
    assert.deepEqual(cycle.find(e => e[0] === 'b'), ['b', 'a', 6, 1]);
    // Links outside the ids, to itself or of no weight are ignored.
    assert.deepEqual(L.partDag(ids, [['a', 'z', 3, 0], ['a', 'a', 3, 0], ['b', 'a', 0, 0]]), []);
    // A pair linked both ways as heavily keeps one side, the one used by the later id.
    assert.deepEqual(keys(L.partDag(ids, [['a', 'b', 3, 0], ['b', 'a', 3, 0]])), ['a>b']);
    // A cycle found past a branch already walked loses only its own lightest link: a uses d, which keeps its place.
    assert.deepEqual(keys(L.partDag(ids, [['a', 'd', 1, 0], ['d', 'b', 3, 0], ['c', 'b', 4, 0], ['b', 'c', 12, 0],
      ['c', 'd', 1, 0]])), ['b>d', 'c>b', 'd>a']);
    """)


def test_linked_children_sit_in_layers_below_what_they_use() -> None:
    _run(r"""
    const WIDE = {w: 1440, h: 900}, parentOf = stage => ({x: 0, y: 0, w: stage.w, h: stage.h, unit: 1, band: 52, depth: 1});
    // A hub every child uses, a chain under it, and a cross link: links in both directions, and one too light to keep.
    // The part's own results use c3.
    const children = sizes(16, 120).map((results, k) => summary('c' + k, results));
    const edges = [];
    for (let k = 1; k < 16; k++) edges.push(['c' + k, 'c0', 20 + k, 2]);
    edges.push(['c2', 'c1', 15, 0], ['c3', 'c2', 12, 1], ['c1', 'c2', 1, 0], ['c9', 'c4', 0, 9], ['c9', 'c5', 1, 0]);
    const part = {part: summary('p', 1000), children, edges, results: [{id: 'p/own'}],
      boundary_edges: [['p/own', 'c3/x', 4, 0]], outside: [['c3/x', 'x', ['p', 'c3']]]};
    for (const stage of [WIDE, PHONE]) {
      const parent = parentOf(stage), kids = L.packPart(part, parent, stage), content = L.contentOf(parent);
      const dag = L.partDag(Object.keys(kids), edges.concat([['p#results', 'c3', 4, 0]]));
      assert.equal(Object.keys(kids).length, 17);
      for (const box of Object.values(kids)) { assert(inside(box, content)); assert.equal(box.axis, 'rows'); assert(box.layer >= 0); }
      disjoint(kids);
      // Every box has one size, and each kept link runs down, from a box in a row above to one below it.
      assert.equal(new Set(Object.values(kids).map(b => b.w.toFixed(3) + 'x' + b.h.toFixed(3))).size, 1);
      for (const [user, used] of dag) assert(kids[user].row > kids[used].row && kids[user].y >= kids[used].y + kids[used].h, user + ' ' + used);
      assert.equal(kids.c0.row, 0);
      // The routes are the kept links, the own results' among them, through the gaps and inside the part's box.
      const routes = kids.$routes;
      assert.deepEqual(routes.map(r => r.from + '>' + r.to).sort(), dag.map(e => e[1] + '>' + e[0]).sort());
      assert(routes.some(r => r.from === 'c3' && r.to === 'p#results'));
      assert(!routes.some(r => r.from === 'c5' && r.to === 'c9'));
      checkRoutes(routes, kids);
      checkStrokes(kids);
      for (const route of routes) {
        for (let k = 0; k < route.points.length; k += 2) assert(inside({x: route.points[k], y: route.points[k + 1], w: 0, h: 0}, parent));
      }
      // The hub's routes leave from one port, in the middle of its foot, and run along one lane: a trunk.
      const hub = routes.filter(r => r.from === 'c0');
      assert(hub.length >= 10 && new Set(hub.map(r => r.points[0] + ',' + r.points[1])).size === 1);
      assert(Math.abs(hub[0].points[0] - kids.c0.x - kids.c0.w / 2) < EPS);
      assert.equal(new Set(hub.map(r => r.points[3].toFixed(6))).size, 1);
      // Rows sit a quarter step apart, so the middle of a gap in one row is never the middle of a box in the next.
      const rows = [], unit = kids.c0.unit;
      for (const box of Object.values(kids)) (rows[box.row] = rows[box.row] || []).push(box);
      rows.forEach(row => row.sort((a, b) => a.x - b.x));
      for (let r = 0; r + 1 < rows.length; r++) for (const [a, b] of [[rows[r], rows[r + 1]], [rows[r + 1], rows[r]]]) {
        for (let k = 0; k + 1 < a.length; k++) {
          const gap = (a[k].x + a[k].w + a[k + 1].x) / 2;
          for (const box of b) assert(Math.abs(gap - box.x - box.w / 2) > 5 * unit, r + ' ' + k);
        }
      }
    }
    // On a phone the boxes are small, so the part opens closer in, centred on its layers rather than at their left.
    const phone = parentOf(PHONE), small = L.packPart(part, phone, PHONE), camera = L.focusCamera(phone, small, PHONE);
    let lo = Infinity, hi = -Infinity;
    for (const box of Object.values(small)) { lo = Math.min(lo, box.x); hi = Math.max(hi, box.x + box.w); }
    assert(camera.z > L.fitCamera(L.contentOf(phone), PHONE).z);
    assert(Math.abs(camera.x + PHONE.w / 2 / camera.z - (lo + hi) / 2) < EPS);
    // Opened as the map opens it, from its children and its own results' card, it comes no closer than keeps the card
    // whole on the stage, though the own-results box, under c0, sits left of the middle.
    const nearHub = Object.assign({}, part, {boundary_edges: [['p/own', 'c0/x', 4, 0]], outside: [['c0/x', 'x', ['p', 'c0']]]});
    const hubBoxes = L.packPart(nearHub, phone, PHONE), ownBox = hubBoxes['p#results'], others = {};
    for (const [id, box] of Object.entries(hubBoxes)) if (id !== 'p#results') others[id] = box;
    const card = L.layoutCommunity(nearHub.results, [], [], ownBox).cards['p/own'], opened = L.focusCamera(phone, others, PHONE, [card]);
    assert(ownBox.layer !== undefined && ownBox.x + ownBox.w < (lo + hi) / 2 && opened.z > L.fitCamera(L.contentOf(phone), PHONE).z);
    assert(card.x >= opened.x - EPS && (card.x + card.w - opened.x) * opened.z <= PHONE.w + EPS, JSON.stringify([card, opened]));
    // A child sits under what it uses: d, using a, sits on a's side of c, which uses b.
    const bary = L.packPart({part: summary('b', 20), children: ['a', 'b', 'c', 'd'].map(id => summary(id, 5)),
      edges: [['c', 'b', 1, 0], ['d', 'a', 1, 0]]}, parentOf(DESKTOP), DESKTOP);
    assert(bary.c.row > bary.b.row && bary.d.row > bary.a.row);
    assert.equal(bary.d.x < bary.c.x, bary.a.x < bary.b.x);
    // Rows follow the links, not the ids: a uses b uses c uses d.
    const rev = L.packPart({part: summary('r', 40), children: ['a', 'b', 'c', 'd'].map(id => summary(id, 10)),
      edges: [['a', 'b', 1, 0], ['b', 'c', 1, 0], ['c', 'd', 1, 0]]}, parentOf(DESKTOP), DESKTOP);
    assert.deepEqual(['d', 'c', 'b', 'a'].map(id => rev[id].row), [0, 1, 2, 3]);
    // Links reaching half of four children are enough, as are links reaching five of eight.
    const layers = boxes => Object.values(boxes).every(box => box.layer !== undefined);
    assert(layers(L.packPart({part: summary('h', 40), children: ['a', 'b', 'c', 'd'].map(id => summary(id, 10)), edges: [['b', 'a', 1, 0]]},
      parentOf(WIDE), WIDE)));
    const eight = Array.from({length: 8}, (_, k) => summary('e' + k, 10));
    assert(layers(L.packPart({part: summary('e', 80), children: eight, edges: [1, 2, 3, 4].map(k => ['e' + k, 'e' + (k - 1), 1, 0])},
      parentOf(WIDE), WIDE)));
    // In a row, boxes using the same keep their order, as does the top row, and a box using two sits under their mean:
    // s1 to s4 use s0; d uses a and c, e only a, b nothing.
    const reading = (boxes, ids) => ids.slice().sort((p, q) => boxes[p].row - boxes[q].row || boxes[p].x - boxes[q].x);
    const fan = L.packPart({part: summary('f', 50), children: ['s0', 's1', 's2', 's3', 's4'].map(id => summary(id, 10)),
      edges: [1, 2, 3, 4].map(k => ['s' + k, 's0', 1, 0])}, parentOf(WIDE), WIDE);
    assert.deepEqual(reading(fan, ['s1', 's2', 's3', 's4']), ['s1', 's2', 's3', 's4']);
    const mean = L.packPart({part: summary('m', 50), children: ['a', 'b', 'c', 'd', 'e'].map(id => summary(id, 10)),
      edges: [['d', 'a', 1, 0], ['d', 'c', 1, 0], ['e', 'a', 1, 0]]}, parentOf(WIDE), WIDE);
    assert.deepEqual(reading(mean, ['a', 'b', 'c']), ['a', 'b', 'c']);
    assert(mean.e.row === mean.d.row && mean.e.x < mean.d.x, JSON.stringify(mean));
    // Where every shape reads, boxes are about ASPECT times as wide as tall, and the rows start at the content's top:
    // four chained children make a column.
    const four = children.slice(0, 4), column = L.packPart({part: summary('f', 1000), children: four,
      edges: four.slice(1).map((c, k) => [c.id, four[k].id, 1, 0])}, parentOf(DESKTOP), DESKTOP);
    assert(column.c0.w / column.c0.h > 1.4 && column.c0.w / column.c0.h < 1.8, JSON.stringify(column.c0));
    assert(Math.abs(column.c0.y - L.contentOf(parentOf(DESKTOP)).y) < EPS);
    // A link from the top row to the bottom one passes the rows of one box between, just past their ends, inside the
    // part's box.
    const skip = L.packPart({part: summary('s', 100), children: ['a', 'b', 'x', 'y', 'z'].map(id => summary(id, 5)),
      edges: [['x', 'a', 5, 0], ['y', 'x', 5, 0], ['z', 'y', 5, 0], ['z', 'b', 4, 0]]}, parentOf(WIDE), WIDE);
    assert.deepEqual([skip.a.row, skip.x.row, skip.y.row, skip.z.row], [0, 1, 2, 3]);
    checkRoutes(skip.$routes, skip);
    const by = skip.$routes.find(r => r.from === 'b' && r.to === 'z').points.filter((v, k) => k % 2 === 0), reach = 2 * GAP * skip.x.unit;
    assert(Math.min(...by) > Math.min(skip.x.x, skip.y.x) - reach && Math.max(...by) < Math.max(skip.x.x + skip.x.w, skip.y.x + skip.y.w) + reach, by.join());
    for (const route of skip.$routes) {
      for (let k = 0; k < route.points.length; k += 2) assert(inside({x: route.points[k], y: route.points[k + 1], w: 0, h: 0}, parentOf(WIDE)));
    }
    """)


def test_layers_give_way_to_strips_where_they_would_not_help() -> None:
    _run(r"""
    const parentOf = stage => ({x: 0, y: 0, w: stage.w, h: stage.h, unit: 1, band: 52, depth: 1});
    const strips = boxes => Object.values(boxes).every(box => box.layer === undefined);
    const children = sizes(16, 120).map((results, k) => summary('c' + k, results));
    for (const stage of [DESKTOP, PHONE]) {
      const parent = parentOf(stage);
      // Children with no link between them stay strips by their size, with no routes.
      const flat = L.packPart({part: summary('q', 1000), children, edges: []}, parent, stage);
      assert(strips(flat));
      assert.equal(flat.$routes.length, 0);
      assert(new Set(Object.values(flat).map(b => b.w.toFixed(3) + 'x' + b.h.toFixed(3))).size > 1);
      // Links that reach fewer than half the children, or fewer than four children, leave the strips as they were and
      // are routed through their gaps.
      for (const [list, links] of [[children, [['c3', 'c2', 5, 0], ['c9', 'c2', 2, 0]]],
                                   [children.slice(0, 3), [['c1', 'c0', 5, 0], ['c2', 'c1', 1, 0]]]]) {
        const sparse = L.packPart({part: summary('s', 1000), children: list, edges: links}, parent, stage);
        const ordered = L.dependencyOrder(list.map(c => ({id: c.id})), links).map(id => list.find(c => c.id === id));
        assert.deepEqual(sparse, L.packPart({part: summary('s', 1000), children: ordered, edges: []}, parent, stage));
        const kept = L.partDag(list.map(c => c.id), links).map(e => e[1] + '>' + e[0]).sort();
        assert(kept.length && kept.every(key => sparse.$routes.some(r => r.from + '>' + r.to === key)), kept.join());
        checkRoutes(sparse.$routes, sparse);
      }
      // Fourteen children each using one of the first three and the one five places on: too tangled for layers, so
      // strips, whose narrow gaps leave out the lighter of two routes that would crowd.
      const tangled = sizes(14, 40).map((results, k) => summary('t' + k, results)), knots = [];
      for (let k = 1; k < 14; k++) knots.push(['t' + k, 't' + (k % 3), 1 + k, 0], ['t' + k, 't' + ((k + 5) % 14), 1, 0]);
      const crowded = L.packPart({part: summary('t', 500), children: tangled, edges: knots}, parent, stage);
      assert(strips(crowded) && crowded.$routes.length > 6);
      checkRoutes(crowded.$routes, crowded);
      checkStrokes(crowded);
      // So do fourteen in a binary tree, each using the one at half its number, where on a phone two routes would
      // otherwise end within a lane of each other, a stroke apart.
      const tree = sizes(14, 40).map((results, k) => summary('c' + k, results));
      const grown = L.packPart({part: summary('p', 1000), children: tree,
        edges: tree.slice(1).map((child, k) => [child.id, 'c' + Math.floor((k + 1) / 2), 1 + (k + 1) % 4, 0])}, parent, stage);
      checkRoutes(grown.$routes, grown);
      checkStrokes(grown);
    }
    const WIDE = {w: 1440, h: 900}, wide = parentOf(WIDE);
    // Links reaching three of eight children leave their strips, as do links reaching three children beside the part's
    // own results.
    const eight = Array.from({length: 8}, (_, k) => summary('e' + k, 10));
    assert(strips(L.packPart({part: summary('e', 80), children: eight, edges: [['e1', 'e0', 1, 0], ['e2', 'e1', 1, 0]]}, wide, WIDE)));
    assert(strips(L.packPart({part: summary('t', 40), children: ['a', 'b', 'c'].map(id => summary(id, 10)),
      edges: [['b', 'a', 1, 0], ['c', 'b', 1, 0]], results: [{id: 't/own'}], boundary_edges: [['t/own', 'c/x', 3, 0]],
      outside: [['c/x', 'x', ['t', 'c']]]}, wide, WIDE)));
    // The read gate weighs the strips' middle box, not their smallest: eleven small children all using the first keep
    // strips on a phone. The card gate lets layers through down to 0.9 of the cards' size: four children using the
    // first beside eight results of the part's own keep layers at 1440 by 900.
    const small = sizes(11, 5).map((results, k) => summary('s' + k, results));
    assert(strips(L.packPart({part: summary('s', 40), children: small, edges: small.slice(1).map(c => [c.id, 's0', 1, 0])},
      parentOf(PHONE), PHONE)));
    const owners = sizes(4, 40).map((results, k) => summary('o' + k, results)), rows = Array.from({length: 8}, (_, k) => ({id: 'w/r' + k}));
    assert(!strips(L.packPart({part: summary('w', 200), children: owners, edges: owners.slice(1).map(c => [c.id, 'o0', 1, 0]), results: rows,
      result_edges: rows.slice(1).map((row, k) => [row.id, rows[k].id, 1, 0])}, wide, WIDE)));
    // Over strips too, the routes leaving one box share a trunk: c5, c9 and c12 use c0, in rows and in columns.
    for (const box of [parentOf(DESKTOP), {x: 0, y: 0, w: 1400, h: 260, unit: 1, band: 52, depth: 1}]) {
      const trunk = L.packPart({part: summary('k', 1000), children, edges: [5, 9, 12].map(k => ['c' + k, 'c0', 3, 0])}, box, DESKTOP);
      const out = trunk.$routes.filter(r => r.from === 'c0');
      assert(strips(trunk) && out.length === 3 && new Set(out.map(r => r.points[0] + ',' + r.points[1])).size === 1, trunk.c0.axis);
    }
    const desk = parentOf(DESKTOP), content = L.contentOf(desk);
    // So do layers whose boxes would read worse than strips: sixteen children all using one, four layers deep, at 900
    // by 780.
    const edges = children.slice(1).map((child, k) => [child.id, 'c0', 21 + k, 2]);
    edges.push(['c2', 'c1', 15, 0], ['c3', 'c2', 12, 1], ['c9', 'c4', 0, 9]);
    const hub = L.packPart({part: summary('p', 1000), children, edges}, desk, DESKTOP);
    assert(strips(hub));
    disjoint(hub);
    checkRoutes(hub.$routes, hub);
    // And layers with no room for their rows: a chain of thirty in a wide, short box.
    const short = {x: 0, y: 0, w: 1400, h: 190, unit: 1, band: 52, depth: 1};
    const chain = Array.from({length: 30}, (_, k) => summary('k' + k, 5));
    const long = L.packPart({part: summary('l', 150), children: chain, edges: chain.slice(1).map((c, k) => [c.id, chain[k].id, 1, 0])},
      short, DESKTOP);
    assert(strips(long));
    disjoint(long);
    for (const box of Object.values(long)) assert(inside(box, L.contentOf(short)));
    // And layers whose own-results box would hold its cards smaller: four chained children form layers beside one result
    // of the part's own, not beside forty.
    const four = children.slice(0, 4), chained = four.slice(1).map((c, k) => [c.id, four[k].id, 1, 0]);
    const withOwn = count => L.packPart({part: summary('o', 1000), children: four, edges: chained,
      results: Array.from({length: count}, (_, k) => ({id: 'o/r' + k}))}, desk, DESKTOP);
    assert(Object.values(withOwn(1)).every(box => box.layer !== undefined));
    assert(strips(withOwn(40)));
    // Links only between the part's own results and its children leave the strips, and are routed through their gaps.
    const six = children.slice(0, 6);
    const ownOnly = L.packPart({part: summary('t', 1000), children: six, edges: [], results: [{id: 't/own'}],
      boundary_edges: six.slice(0, 4).map(c => ['t/own', c.id + '/x', 3, 0]),
      outside: six.slice(0, 4).map(c => [c.id + '/x', 'x', ['t', c.id]])}, desk, DESKTOP);
    assert(strips(ownOnly));
    assert(ownOnly.$routes.length >= 3 && ownOnly.$routes.every(r => r.to === 't#results'));
    for (const box of Object.values(ownOnly)) assert(inside(box, content));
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
