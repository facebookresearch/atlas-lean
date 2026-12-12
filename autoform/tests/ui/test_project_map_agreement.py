"""The project map draws the links each node's click view shows, at every level (#884), in jsdom (not browser evidence).

The fixture copies ATLAS's Horn satisfiability folder: its nine results, the nineteen links among them and its links to
the folders beside it, as the wiki's build derives them from the Lean, inside a folder that also holds statements of its
own beside its subfolders. Each walk opens the map at one part and records what it draws, what its reading pane lists
and what each result's local graph shows; the tests compare those here. The tests compare the map with its own click
views; they do not check either against the dependency graph aggregated to each level.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import re
from urllib.parse import quote, unquote

import pytest

from autoform_cli.ui import project_map, render, site_files
from tests.dom_fixture import run_dom
from tests.ui.test_project_map_client import _HARNESS

_PL = "Logic/propositional-logic"
_HORN = f"{_PL}/horn-satisfiability"
_CNF = f"{_PL}/conjunctive-normal-form"
_DPLL = f"{_PL}/dpll-algorithm"
_SOLVER = f"{_DPLL}/a-deterministic-dpll-solver"
_PROGRAMS = f"{_PL}/logic-programs"
_FAGES = f"{_PL}/fages-stable-models-of-tight-programs-completion-models"
_DATALOG_HORN = f"{_PL}/finite-ground-positive-program-to-data-datalog-horn-correspo"
_SAT = "TheoryOfComputation/np-completeness/satisfiability"
_STABLE = f"{_SAT}/stable-model-existence"
_DATALOG = "ComputerScience/databases/datalog"
# Two areas of two chapters each, so the map has a level of regions above its chapters, as ATLAS's has.
_FL, _DM = "Foundations & Logic", "Discrete Mathematics & Computer Science"
_FL_REGION, _DM_REGION = f"region:{_FL}", f"region:{_DM}"

_SCOPES = [
    ("Logic", "roadmap", "Logic", {"area": _FL}),
    (_PL, "Logic", "Propositional logic and satisfiability", {}),
    (_HORN, _PL, "Horn satisfiability", {"navigation": "module"}),
    (_CNF, _PL, "Conjunctive normal form", {"navigation": "module"}),
    (_DPLL, _PL, "DPLL algorithm", {}),
    (_SOLVER, _DPLL, "A deterministic DPLL solver", {"navigation": "module"}),
    (_PROGRAMS, _PL, "Logic programs", {}),
    ("SetTheory", "roadmap", "Set theory", {"area": _FL}),
    ("SetTheory/ordinals", "SetTheory", "Ordinals", {}),
    ("TheoryOfComputation", "roadmap", "Theory of Computation", {"area": _DM}),
    ("TheoryOfComputation/np-completeness", "TheoryOfComputation", "NP-completeness", {}),
    (_SAT, "TheoryOfComputation/np-completeness", "Satisfiability and constraint satisfaction", {}),
    (_STABLE, _SAT, "Stable model existence", {"navigation": "module"}),
    ("ComputerScience", "roadmap", "Computer Science", {"area": _DM}),
    ("ComputerScience/databases", "ComputerScience", "Databases", {}),
    (_DATALOG, "ComputerScience/databases", "Datalog", {}),
]
_DONE, _PLANNED = "fully_proved", "planned"
# Each folder's results in reading order. The two statements straight in propositional logic are planned pages, as on
# the wiki.
_RESULTS = {
    _HORN: [("is-horn", "Horn formula"), ("body-in", "Body of a clause contained in a set"),
            ("derive", "Forward-chaining step"), ("close", "Forward-chaining closure"),
            ("least-model", "Least model candidate"),
            ("least-model-le", "On Horn formulas, the least model candidate lies below every model"),
            ("satisfies-least-model-iff", "Horn satisfiability via the least model"),
            ("horn-sat", "Horn satisfiability test"),
            ("horn-sat-eq-true-iff", "Correctness of the Horn satisfiability test")],
    _CNF: [("cnf", "CNF formula"), ("cnfclause", "CNF clause"), ("vars-2", "Variables of a CNF formula"),
           ("vars", "Variables of a clause"), ("satisfies", "Satisfaction of a literal"),
           ("satisfies-2", "Satisfaction of a clause"), ("satisfies-3", "Satisfaction of a CNF formula"),
           ("cnfsat", "Satisfiability of a CNF formula"),
           ("cnf-sat-iff-exists-satisfies", "Satisfiability means having a satisfying assignment")],
    _SOLVER: [("formula-satisfied", "Boolean formula satisfaction check"),
              ("clause-satisfied", "Boolean clause satisfaction check")],
    _PROGRAMS: [("clark-completion-of-a-normal-program", "Clark completion of a normal program"),
                ("tight-normal-program", "Tight normal program"),
                ("stable-models-of-tight-programs-are-the-supported-models",
                 "Stable models of tight programs are the supported models"),
                ("models-of-the-completion-are-the-supported-models",
                 "Models of the completion are the supported models")],
    _PL: [(_FAGES.rsplit("/", 1)[1], "Fages: stable models of tight programs = completion models"),
          (_DATALOG_HORN.rsplit("/", 1)[1], "Finite ground positive programs as Datalog: the Horn correspondence")],
    _STABLE: [("is-stable-model", "Stable models of a normal logic program"),
              ("stable-model-existence-instance", "Stable model existence instance"), ("reduct", "Reduct of a normal program")],
    _DATALOG: [("datalog-program", "Datalog program")],
    "SetTheory/ordinals": [("ordinal", "Ordinal")],
}
_PLANNED_RESULTS = {_FAGES, _DATALOG_HORN} | {f"{_PROGRAMS}/{name}" for name, _title in _RESULTS[_PROGRAMS]}


def _records() -> list[dict[str, object]]:
    records: list[dict[str, object]] = [
        {"id": "roadmap", "kind": "scope", "title": "ATLAS roadmap", "parent": None, "result": False}]
    records += [{"id": key, "kind": "scope", "title": title, "parent": parent, "result": False, **extra}
                for key, parent, title, extra in _SCOPES]
    records += [{"id": f"{folder}/{name}", "kind": "node", "title": title, "parent": folder, "result": True,
                 "status": _PLANNED if f"{folder}/{name}" in _PLANNED_RESULTS else _DONE}
                for folder, rows in _RESULTS.items() for name, title in rows]
    return records


def _relations() -> list[project_map.Relation]:
    def h(name: str) -> str:
        return f"{_HORN}/{name}"

    def c(name: str) -> str:
        return f"{_CNF}/{name}"

    def s(name: str) -> str:
        return f"{_SOLVER}/{name}"

    def p(name: str) -> str:
        return f"{_PROGRAMS}/{name}"

    def m(name: str) -> str:
        return f"{_STABLE}/{name}"

    # (result, what its statement uses, what only its proof uses). Horn satisfiability's links are the wiki build's own.
    # The folders around it keep what they share with it and a few links of their own, none of which a transitive
    # reduction drops.
    uses: list[tuple[str, list[str], list[str]]] = [
        (h("is-horn"), [c("cnf"), c("cnfclause")], []),
        (h("body-in"), [c("cnfclause")], []),
        (h("derive"), [h("body-in"), c("cnf"), c("cnfclause")], []),
        (h("close"), [h("derive"), c("cnf"), c("vars-2")], []),
        (h("least-model"), [h("close"), c("cnf")], []),
        (h("least-model-le"), [h("is-horn"), h("least-model"), c("cnf"), c("satisfies-3")],
         [h("body-in"), h("close"), h("derive"), c("vars-2"), c("cnfclause"), c("satisfies-2"), c("vars"),
          c("satisfies")]),
        (h("satisfies-least-model-iff"), [h("is-horn"), h("least-model"), c("cnf"), c("satisfies-3"), c("cnfsat")],
         [h("body-in"), h("close"), h("derive"), h("least-model-le"), c("vars-2"), c("cnfclause"), c("satisfies-2"),
          c("vars"), c("satisfies"), c("cnf-sat-iff-exists-satisfies")]),
        (h("horn-sat"), [h("least-model"), c("cnf"), s("formula-satisfied")], []),
        (h("horn-sat-eq-true-iff"), [h("is-horn"), h("horn-sat"), c("cnf"), c("cnfsat")],
         [h("least-model"), h("satisfies-least-model-iff"), s("clause-satisfied"), s("formula-satisfied"),
          c("satisfies-3"), c("cnfclause"), c("satisfies-2")]),
        (c("cnf"), [c("cnfclause")], []),
        (c("vars-2"), [c("vars")], []),
        (c("satisfies-2"), [c("satisfies")], []),
        (c("satisfies-3"), [c("satisfies-2")], []),
        (c("cnfsat"), [c("satisfies-3")], []),
        (c("cnf-sat-iff-exists-satisfies"), [c("cnfsat")], []),
        (s("formula-satisfied"), [s("clause-satisfied")], []),
        (p("stable-models-of-tight-programs-are-the-supported-models"), [p("tight-normal-program")], []),
        (p("models-of-the-completion-are-the-supported-models"), [p("clark-completion-of-a-normal-program")], []),
        (_FAGES, [m("is-stable-model"), p("clark-completion-of-a-normal-program"), p("tight-normal-program")],
         [p("stable-models-of-tight-programs-are-the-supported-models"),
          p("models-of-the-completion-are-the-supported-models")]),
        (_DATALOG_HORN, [f"{_DATALOG}/datalog-program"], []),
        (m("is-stable-model"), [h("close"), m("stable-model-existence-instance"), m("reduct")], []),
    ]
    return [(user, used, 1, 0) for user, statement, _proof in uses for used in statement] + [
        (user, used, 0, 1) for user, _statement, proof in uses for used in proof]


class _Drift(Exception):
    """A walk did not see what a test needs, or the map drew a path the tests cannot read: the tests need fixing."""


class _Map:
    """The parts the build made, regions included, each with the parts above it; and the part each result is in."""

    def __init__(self, files: dict[str, object]) -> None:
        self.path: dict[str, list[str]] = {}
        self.home: dict[str, str] = {}
        self.title: dict[str, str] = {}
        for name, shard in files.items():
            if not name.startswith("parts/"):
                continue
            for part, body in shard["parts"].items():  # type: ignore[attr-defined]
                self.path[part] = [step for step, _title in body["path"]]
                self.title[part] = body["part"]["title"]
                for row in body.get("results", ()):
                    self.home[row["id"]], self.title[row["id"]] = part, row["title"]
        self.named = {self.title[part]: part for part in self.path}
        # The map draws a part's own results beside its children as a part of their own, titled "<part> itself".
        self.named |= {f"{self.title[part]} itself": f"{part}#results" for part in self.path}

    def chain(self, node: str) -> list[str]:
        """The parts that hold ``node``, outermost first, ending with ``node`` itself when it is a part. A folder's box of
        its own results, keyed ``<folder>#results``, counts as the folder."""
        node = node.removesuffix("#results")
        return self.path[self.home.get(node, node)]

    def results(self, part: str) -> list[str]:
        return sorted(result for result, home in self.home.items() if home == part)

    def lift(self, node: str, depth: int) -> str:
        """The part at ``depth`` that holds ``node``, or its deepest when that is shallower: how links name a part."""
        chain = self.chain(node)
        return chain[min(depth, len(chain)) - 1]

    def below(self, node: str, part: str) -> str | None:
        """The child of ``part`` that holds ``node``, or None when no child of ``part`` holds it."""
        chain = self.chain(node)
        return chain[chain.index(part) + 1] if part in chain[:-1] else None


# The paths that are no link the map draws between two nodes: the dots flowing along an arrow or a route, a local
# graph's dotted "via n" edge, which stands for results it does not draw, and its faint "li:" links, which the map of
# the focus's part leaves out, since other links there imply them.
_NOT_LINKS = ("flow:", "cflow:", "lv:", "li:")


def _links(path: dict[str, str | None]) -> list[tuple[str, str]]:
    """The (used, user) pairs one drawn path shows. A fix that draws a new kind of link teaches this its key."""
    key = str(path["key"])
    if key.startswith(_NOT_LINKS):
        return []
    kind, _, rest = key.partition(":")
    if kind == "link":  # a part's arrow, link:uses:<a part it uses> or link:used-by:<a part that uses it>
        # The part is the picked one, or with nothing picked the one the view is in, which a part opened by a second
        # click is.
        owner = path["picked"] or path["focus"]
        if owner is None:
            raise _Drift(f"the map draws {key!r} with no part picked or in view: teach _links whose arrow it is")
        role, _, other = rest.partition(":")
        return [(other, owner)] if role == "uses" else [(owner, other)]
    if kind in ("croute", "proute"):  # a route between two result cards or, at rest, two parts: <kind>:<used>><user>,
        # with two heads for a link both ways
        used, _, user = rest.partition(">")
        return [(used, user)] + ([(user, used)] if path["start"] not in (None, "none") else [])
    if kind == "lr":  # a link in a result's local graph, which names its ends
        return [(str(path["from"]), str(path["to"]))]
    raise _Drift(f"the map draws a path keyed {key!r}, which _links cannot read: teach it the nodes the path joins")


def _around(look: dict, node: str) -> set[tuple[str, str]]:
    """What ``node`` is drawn linked to: ("uses", other) and ("used by", other)."""
    out: set[tuple[str, str]] = set()
    for path in look["paths"]:
        for used, user in _links(path):
            if user == node and used != node:
                out.add(("uses", used))
            elif used == node and user != node:
                out.add(("used by", user))
    return out


def _crossing(tree: _Map, look: dict, part: str) -> set[tuple[str, str]]:
    """What is drawn linking ``part`` to parts outside it, each named at ``part``'s depth, as its own links name them.

    A link to a part above ``part`` has no such end, as no part's links name a part above it.
    """
    depth, out = len(tree.chain(part)), set()
    for path in look["paths"]:
        for used, user in _links(path):
            user_inside, used_inside = part in tree.chain(user), part in tree.chain(used)
            if user_inside == used_inside:
                continue
            other = tree.lift(used if user_inside else user, depth)
            if other not in tree.chain(part):
                out.add(("uses" if user_inside else "used by", other))
    return out


def _reach(tree: _Map, look: dict, part: str, pane: dict) -> set[tuple[str, str]]:
    """What ``_crossing`` finds, each end read as the neighbours ``pane`` lists that it stands for: itself, or those it
    holds. A closed tile shallower than ``part`` hides neighbours that a closer view draws as tiles of their own."""
    listed = [(side, tree.named[title]) for side, role in (("uses", "uses"), ("used by", "usedBy"))
              for title in pane[role] if title in tree.named]
    out: set[tuple[str, str]] = set()
    for side, other in _crossing(tree, look, part):
        out |= {(side, near) for role, near in listed if role == side and other in tree.chain(near)} or {(side, other)}
    return out


def _shown(tree: _Map, look: dict, node: str) -> str:
    """The part whose box the map draws for ``node``: its own, or that of the closed part hiding it. Off the stage,
    where it draws no boxes, the part an arrow's key names stands for what it holds; else ``node``."""
    if node in look["parts"]:
        return node
    chain = tree.chain(node)
    drawn = [part for part in chain if part in look["parts"]]
    if drawn:
        return drawn[-1]
    keyed = {str(path["key"]).split(":", 2)[2] for path in look["paths"] if str(path["key"]).startswith("link:")}
    named = [part for part in chain if part in keyed]
    return named[-1] if named else node


def _named(tree: _Map, links: set[tuple[str, str]]) -> str:
    return "; ".join(f"{side} {tree.title.get(other, other)}" for side, other in sorted(links)) or "nothing"


def _click_view(tree: _Map, walk: dict, result: str) -> dict:
    """What a click on ``result`` showed: its local graph, which must draw each of its links as an edge."""
    local = walk["local"][result]
    if not local["local"] or local["local"]["title"] != tree.title[result]:
        raise _Drift(f"a click on {tree.title[result]} did not open its local graph")
    if local["local"]["chips"] or local["local"]["more"]:
        raise _Drift(f"{tree.title[result]}'s local graph folds links into hubs or '+n more', which the comparison misses")
    return local


# What a walk records at each step: every keyed path the map draws, each part's and result's box, the reading pane's
# lists and the local graph's panel. A walk opens each result's local graph in turn, with the view zoomed out until the
# whole graph is on the stage; picks each part and clicks it again to open it; then picks what holds a result's card.
# Escape comes back each time.
_WALK = r"""
const problems = [], canvas = $('.pm-stage').querySelector('svg');
// What a step that finds nothing to press records: where the trail says the view is, and what the stage's hint says.
const missing = what => problems.push('no ' + what + ' at ' + $$('.pm-trail li').map(item => item.textContent).join(' > ') +
  ': ' + $('.pm-hint').textContent);
const tile = id => $$('.pm-part').find(node => node.getAttribute('data-part') === id);
const card = id => $$('.pm-result').find(node => node.getAttribute('data-result') === id);
const box = node => ['x', 'y', 'width', 'height'].map(name => Number(node.querySelector('rect').getAttribute(name)));
const texts = prefix => Object.fromEntries($$('text').filter(node => (node.dataset.key || '').startsWith(prefix))
  .map(node => [node.dataset.key.slice(prefix.length), node.textContent]));
const marked = name => { const node = $('.pm-part.' + name); return node && node.getAttribute('data-part'); };
function look() {
  const here = marked('pm-picked'), focus = marked('pm-focus');
  const reader = $('.pm-reader'), panel = $('.pm-local');
  const listed = role => { const section = reader.querySelector('.pm-links.pm-' + role);
    return section ? $$('.pm-link-name', section).map(name => name.querySelector('span').textContent) : []; };
  return {
    hash: location.hash, picked: here,
    paths: $$('path[data-key]').filter(path => !path.closest('.pm-ghost, .pm-flying')).map(path => ({
      key: path.dataset.key, picked: here, focus, d: path.getAttribute('d'), start: path.getAttribute('marker-start'),
      from: path.getAttribute('data-from'), to: path.getAttribute('data-to')})),
    parts: Object.fromEntries($$('.pm-part').map(node => [node.getAttribute('data-part'), box(node)])),
    results: Object.fromEntries($$('.pm-result').map(node => [node.getAttribute('data-result'),
      {box: box(node), titled: node.classList.contains('pm-card')}])),
    pane: {title: reader.querySelector('h2') ? reader.querySelector('h2').textContent : null, uses: listed('uses'),
      usedBy: listed('used-by'), flows: $$('.pm-flow > span', reader).map(span => span.textContent)},
    local: panel.hidden ? null : {title: panel.querySelector('.pm-local-title strong')?.textContent ?? null,
      chips: $$('.pm-hub', panel).map(chip => chip.textContent), more: Object.values(texts('lmore:'))},
  };
}
// The smallest part drawn around a result's card: a click on it picks what holds the card.
function holder(id) {
  const [x, y, w, h] = box(card(id)), mx = x + w / 2, my = y + h / 2, area = node => box(node)[2] * box(node)[3];
  return $$('.pm-part').filter(node => { const [bx, by, bw, bh] = box(node); return bx <= mx && mx <= bx + bw && by <= my && my <= by + bh; })
    .sort((a, b) => area(a) - area(b))[0];
}
await wait(20);
// Escape, as often as it takes to come back where the walk opened, with nothing picked.
const home = decodeURIComponent(location.hash);
const away = () => !$('.pm-local').hidden || decodeURIComponent(location.hash) !== home || Boolean(marked('pm-picked'));
async function back() {
  for (let step = 0; step < 6 && away(); step++) { emit(document, 'keydown', {key: 'Escape'}); await wait(40); }
  if (away()) problems.push('Escape did not come back to ' + (home || 'the whole project'));
}
const walked = {rest: look(), local: {}, kids: {}, holders: {}, problems};
for (const id of args.results) {
  if (!card(id)) { missing('card for ' + id); continue; }
  await press(card(id).querySelector('rect')); await wait(20);
  for (let step = 0; step < 4; step++) { emit(canvas, 'keydown', {key: '-'}); await wait(5); }
  walked.local[id] = look();
  await back();
}
for (const id of args.kids) {
  if (!tile(id)) { missing('tile for ' + id); continue; }
  await press(tile(id).querySelector('rect')); await wait(20);
  const picked = look();
  await press(tile(id).querySelector('rect')); await wait(20);
  walked.kids[id] = {picked, opened: look()};
  await back();
}
for (const id of args.holders) {
  if (!card(id)) { missing('card for ' + id); continue; }
  const node = holder(id);
  await press(node.querySelector('rect')); await wait(20);
  walked.holders[id] = {part: node.getAttribute('data-part'), look: look()};
  await back();
}
return walked;
"""
# Where each walk opens the map (None: the whole project): the parts it picks and opens there; the results whose local
# graphs it opens (None: each result the part holds); and the results whose holders it picks, by a click beside their
# cards. From the region, Horn satisfiability's neighbour Satisfiability hides inside the closed NP-completeness tile.
_WALKS: dict[str | None, tuple[list[str], list[str] | None, list[str]]] = {
    None: ([_FL_REGION, _DM_REGION], [], []),
    _FL_REGION: (["Logic", "SetTheory", _HORN], [], []),
    "Logic": ([_PL], [], []),
    _PL: ([_HORN, _CNF, _DPLL, _PROGRAMS], [_FAGES], [_FAGES]),
    _HORN: ([], None, []),
    _CNF: ([], None, []),
    _PROGRAMS: ([], None, []),
}


def _walk_atlas(tmp: Path) -> tuple[_Map, dict[str | None, dict]]:
    files = project_map.build_project_map(_records(), _relations())
    project_map.write_project_map(tmp / "map", files)
    tree = _Map(files)
    if tree.chain("Logic")[0] != _FL_REGION or tree.chain("TheoryOfComputation")[0] != _DM_REGION:
        raise _Drift("the build names its regions otherwise: update _FL_REGION and _DM_REGION")
    assets = dict(render._map_assets("ATLAS roadmap"))
    bundle = tmp / "project-map.js"
    bundle.write_text(assets[site_files.MAP_SCRIPT], encoding="utf-8")
    walks: dict[str | None, dict] = {}
    for at, (kids, results, holders) in _WALKS.items():
        args = {"bundle": str(bundle), "map": str(tmp / "map"), "hold": "", "fail": "", "before": "",
                "kids": kids, "results": tree.results(at) if results is None and at else results or [], "holders": holders}
        url = "https://blueprint.example.invalid/" + site_files.MAP_PAGE + (f"#part={quote(at, safe='/')}" if at else "")
        where = tree.title[at] if at else "the whole project"
        try:
            walks[at] = json.loads(run_dom(_HARNESS + _WALK, page=assets[site_files.MAP_PAGE], url=url, args=args, timeout=300))
        except AssertionError as error:
            raise _Drift(f"the walk at {where} broke:\n{error}") from error
    return tree, walks


@pytest.fixture(scope="module")
def atlas(tmp_path_factory: pytest.TempPathFactory) -> tuple[_Map, dict[str | None, dict]]:
    tree, walks = _walk_atlas(tmp_path_factory.mktemp("atlas"))
    problems = [f"at {tree.title[at] if at else 'the whole project'}, {problem}" for at, walk in walks.items()
                for problem in walk["problems"]]
    if problems:
        raise _Drift("; ".join(problems))
    return tree, walks


def test_a_picked_part_draws_an_arrow_to_each_part_its_pane_lists(atlas: tuple[_Map, dict]) -> None:
    """Each side names a part by the box the map draws for it, so arrows into a closed tile meet the parts it hides.
    Only arrows count: a link drawn at rest stays where no arrow replaces it, and would hide a missing one."""
    tree, walks = atlas
    wrong, arrows = [], 0
    for walk in walks.values():
        for kid, states in walk["kids"].items():
            picked = states["picked"]
            if picked["picked"] != kid or picked["pane"]["title"] != tree.title[kid]:
                raise _Drift(f"a click on {tree.title[kid]} did not pick it")
            only = dict(picked, paths=[path for path in picked["paths"] if str(path["key"]).startswith("link:")])
            drawn = {(side, _shown(tree, picked, other)) for side, other in _around(only, kid)}
            listed = {(side, _shown(tree, picked, tree.named[title])) for side, role in (("uses", "uses"), ("used by", "usedBy"))
                      for title in picked["pane"][role]}
            arrows += len(drawn)
            if drawn != listed:
                wrong.append(f"{tree.title[kid]}: arrows to {_named(tree, drawn)}; its pane lists {_named(tree, listed)}")
    if not arrows:
        raise _Drift("no picked part drew an arrow")
    assert not wrong, "\n".join(wrong)


def test_the_whole_projects_pane_lists_the_links_its_regions_arrows_draw(atlas: tuple[_Map, dict]) -> None:
    tree, walks = atlas
    whole = walks[None]
    drawn = {f"{tree.title[user]} uses {tree.title[used]}" for states in whole["kids"].values()
             for path in states["picked"]["paths"] if path["key"].startswith("link:") for used, user in _links(path)}
    if not drawn:
        raise _Drift("no region drew an arrow")
    assert drawn == set(whole["rest"]["pane"]["flows"])


@pytest.mark.parametrize("folder", [
    pytest.param(_HORN, id="horn-satisfiability"),
    pytest.param(_CNF, id="conjunctive-normal-form"),
    pytest.param(_PROGRAMS, id="logic-programs"),
])
def test_inside_a_folder_the_map_links_each_result_to_what_its_click_view_shows(atlas: tuple[_Map, dict], folder: str) -> None:
    """The routes between a folder's cards at rest, against each result's local graph, both cut to the folder."""
    tree, walks = atlas
    walk, wrong = walks[folder], []
    untitled = [tree.title[result] for result in tree.results(folder) if not walk["rest"]["results"].get(result, {}).get("titled")]
    if untitled:
        raise _Drift(f"cards without titles, which draw no routes, where the walk opens {tree.title[folder]}: {untitled}")
    for result in tree.results(folder):
        drawn = {(side, other) for side, other in _around(walk["rest"], result) if tree.home.get(other) == folder}
        shown = {(side, other) for side, other in _around(_click_view(tree, walk, result), result)
                 if tree.home.get(other) == folder}
        if drawn != shown:
            wrong.append(f"{tree.title[result]}: the map draws {_named(tree, drawn)}; its click view shows {_named(tree, shown)}")
    assert not wrong, "\n".join(wrong)


@pytest.mark.parametrize(("at", "part"), [
    pytest.param(None, _FL_REGION, id="region"),
    pytest.param(None, _DM_REGION, id="other-region"),
    pytest.param(_FL_REGION, "Logic", id="chapter"),
    pytest.param("Logic", _PL, id="propositional-logic"),
    pytest.param(_PL, _HORN, id="horn-satisfiability"),
    pytest.param(_PL, _CNF, id="conjunctive-normal-form"),
    pytest.param(_PL, _DPLL, id="dpll-algorithm"),
])
def test_a_part_opened_by_a_second_click_keeps_its_links_to_other_parts(
    atlas: tuple[_Map, dict], at: str | None, part: str,
) -> None:
    """What a picked part's arrows reach, against what is drawn crossing its border once a second click opens it, each
    read as the neighbours the picked part's pane lists."""
    tree, walks = atlas
    states = walks[at]["kids"][part]
    pane = states["picked"]["pane"]
    picked = _reach(tree, states["picked"], part, pane)
    if not picked:
        raise _Drift(f"picking {tree.title[part]} drew no arrow")
    if unquote(states["opened"]["hash"].removeprefix("#part=")) != part:
        raise _Drift(f"a second click on {tree.title[part]} did not open it")
    opened = _reach(tree, states["opened"], part, pane)
    assert opened == picked, f"picked, arrows to {_named(tree, picked)}; opened, links to {_named(tree, opened)}"


def test_picking_a_folders_own_statements_draws_an_arrow_to_each_subfolder_they_use(atlas: tuple[_Map, dict]) -> None:
    """Fages's theorem sits straight in propositional logic and uses four results in logic programs. A click beside its
    card picks what holds it, which draws an arrow to each subfolder its click view reaches; logic programs' pane lists
    what uses it."""
    tree, walks = atlas
    walk = walks[_PL]
    shown = {(side, child) for side, other in _around(_click_view(tree, walk, _FAGES), _FAGES)
             if (child := tree.below(other, _PL))}
    if not shown:
        raise _Drift(f"{tree.title[_FAGES]}'s local graph shows nothing in a subfolder")
    held = walk["holders"][_FAGES]
    drawn = {(side, child) for side, other in _around(held["look"], held["part"]) if (child := tree.below(other, _PL))}
    users = walk["kids"][_PROGRAMS]["picked"]["pane"]["usedBy"]
    assert drawn == shown and users, (
        f"picking {held['part']} draws arrows to {_named(tree, drawn)}; {tree.title[_FAGES]}'s click view shows "
        f"{_named(tree, shown)}; {tree.title[_PROGRAMS]}'s pane lists as using it {users or 'nothing'}")


_NUMBER = re.compile(r"-?\d+(?:\.\d+)?")
# Paths carry one decimal place; anything further from a box's border than this does not meet it.
_TOUCH = 1.5
# bow() runs an arrow between boxes closer than this along the gap between them (gapRun), its ends on their edges.
_NEIGHBOURS = 60


def _ends(d: str) -> tuple[tuple[float, float], tuple[float, float]]:
    numbers = [float(number) for number in _NUMBER.findall(d)]
    return (numbers[0], numbers[1]), (numbers[-2], numbers[-1])


def _inside(point: tuple[float, float], rect: list[float]) -> float:
    """How far ``point`` lies inside ``rect``, from its nearest side; 0 when it is on or outside it."""
    x, y = point
    left, top, width, height = rect
    return max(0.0, min(x - left, left + width - x, y - top, top + height - y))


def _outside(point: tuple[float, float], rect: list[float]) -> float:
    """How far ``point`` lies outside ``rect``; 0 when it is on or inside it."""
    x, y = point
    left, top, width, height = rect
    return math.hypot(max(left - x, 0.0, x - left - width), max(top - y, 0.0, y - top - height))


def _apart(a: list[float], b: list[float]) -> float:
    return math.hypot(max(0.0, b[0] - a[0] - a[2], a[0] - b[0] - b[2]), max(0.0, b[1] - a[1] - a[3], a[1] - b[1] - b[3]))


# The harness reports every element, the map's stage included, as 1200 by 800 px.
_STAGE_W, _STAGE_H = 1200, 800


def _on_stage(rect: list[float]) -> bool:
    left, top, width, height = rect
    return left < _STAGE_W and left + width > 0 and top < _STAGE_H and top + height > 0


def _misses(tree: _Map, path: dict, ends: list[str], boxes: list[list[float]]) -> list[str]:
    """Where ``path`` ends off the border of the box at that end, ``ends`` naming the boxes from its start."""
    wrong = []
    for point, end, rect in zip(_ends(path["d"]), ends, boxes):
        inside, outside = _inside(point, rect), _outside(point, rect)
        if inside > _TOUCH or outside > _TOUCH:
            wrong.append(f"{path['key']}: an end {inside:.0f} px inside and {outside:.0f} px outside {tree.title.get(end, end)}")
    return wrong


def test_a_picked_parts_arrows_start_and_end_on_the_borders_of_the_boxes_they_join(atlas: tuple[_Map, dict]) -> None:
    """An arrow to a neighbour hidden in a closed tile ends on that tile's border. Opened parts are left out: their
    neighbours lie off the stage, where an arrow ends at the stage's edge."""
    tree, walks = atlas
    looks = [states["picked"] for walk in walks.values() for states in walk["kids"].values()] + [
        held["look"] for walk in walks.values() for held in walk["holders"].values()]
    wrong, neighbours, hidden = [], 0, 0
    for look in looks:
        # The closed tiles hiding a neighbour the pane lists: an arrow to it may be keyed by the neighbour or the tile.
        hiding = {_shown(tree, look, part) for title in look["pane"]["uses"] + look["pane"]["usedBy"]
                  if (part := tree.named.get(title)) and _shown(tree, look, part) != part}
        for path in look["paths"]:
            if not path["key"].startswith("link:"):
                continue
            nodes = list(_links(path)[0])
            ends = [_shown(tree, look, node) for node in nodes]
            boxes = [look["parts"].get(end) for end in ends]
            if not all(rect and _on_stage(rect) for rect in boxes):
                continue  # an end off the stage
            neighbours += _apart(*boxes) < _NEIGHBOURS
            hidden += ends != nodes or not hiding.isdisjoint(ends)
            wrong += _misses(tree, path, ends, boxes)
    if not neighbours or not hidden:
        raise _Drift("the walks drew no arrow " + ("between neighbours in the grid" if not neighbours else
                                                    "to a neighbour hidden in a closed tile"))
    assert not wrong, "\n".join(wrong)


def test_routes_between_result_cards_start_and_end_on_their_borders(atlas: tuple[_Map, dict]) -> None:
    """On the map, in every state the walks record, and in each local graph."""
    tree, walks = atlas
    looks = [walk["rest"] for walk in walks.values()] + [look for walk in walks.values() for look in walk["local"].values()] + [
        look for walk in walks.values() for states in walk["kids"].values() for look in states.values()]
    wrong, checked = [], 0
    for look in looks:
        cards = {key: value["box"] for key, value in look["results"].items()}
        for path in look["paths"]:
            if not path["key"].startswith(("croute:", "lr:")):
                continue
            nodes = list(_links(path)[0])
            if not all(node in cards for node in nodes):
                continue  # an end off the stage
            checked += 1
            wrong += _misses(tree, path, nodes, [cards[node] for node in nodes])
    if not checked:
        raise _Drift("the walks drew no route between cards")
    assert not wrong, "\n".join(wrong)
