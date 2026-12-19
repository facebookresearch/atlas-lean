from __future__ import annotations

import json
from pathlib import Path

import pytest

from autoform_cli.graph import Graph, Node, _countable
from autoform_cli.status import derive
from autoform_cli.ui.graph_pages import write_graph_data
from autoform_cli.ui.graph_views import ViewNode, full_view


def _graph(tmp_path: Path) -> Graph:
    blueprint = tmp_path / "blueprint"
    roadmap = blueprint / "roadmap"
    for group, title in (("a", "Foundations"), ("b", "Main chapter"), ("c", "Applications")):
        page = roadmap / group / "README.md"
        page.parent.mkdir(parents=True, exist_ok=True)
        page.write_text(f"---\nkind: roadmap\n---\n\n# {title}\n", encoding="utf-8")

    def node(node_id: str, title: str, **kwargs) -> Node:
        return Node(
            id=node_id,
            title=title,
            path=roadmap / f"{node_id}.md",
            dependencies=kwargs.pop("dependencies", ()),
            **kwargs,
        )

    nodes = {
        "a/base": node(
            "a/base",
            "Base object",
            declaration="def",
            statement_formalized=True,
        ),
        "b/bridge": node(
            "b/bridge",
            "Bridge lemma",
            dependencies=("a/base",),
            statement_dependencies=("a/base",),
            declaration="lemma",
        ),
        "b/top": node(
            "b/top",
            "Main theorem",
            dependencies=("b/bridge", "a/base"),
            statement_dependencies=("b/bridge",),
            proof_dependencies=("a/base",),
            declaration="theorem",
        ),
        "c/use": node(
            "c/use",
            "Application",
            dependencies=("b/top",),
            statement_dependencies=("b/top",),
            declaration="theorem",
        ),
    }
    return Graph(blueprint_dir=blueprint, nodes=nodes)


def test_checked_catalog_has_a_neutral_inventory_presentation_status(tmp_path: Path) -> None:
    roadmap = tmp_path / "blueprint/roadmap"
    graph = Graph(
        tmp_path / "blueprint",
        {
            "result": Node(
                "result",
                "Result",
                roadmap / "result.md",
                (),
                declaration="theorem",
            ),
            "catalog": Node(
                "catalog",
                "Existing module",
                roadmap / "catalog.md",
                (),
                catalog="module",
                statement_formalized=True,
                proof_formalized=True,
            ),
        },
    )
    statuses = derive(graph)

    assert statuses["catalog"].key == "fully_proved"

    complete = full_view(graph, statuses)
    inventory = next(node for node in complete.nodes if node.id == "catalog")
    assert inventory.catalog == "module"
    assert inventory.status_counts == (("inventory_checked", 1),)
    assert inventory.status_key == "planned"


def test_status_rings_count_only_leaves_that_declare_something(tmp_path: Path) -> None:
    """A prose leaf is not a formalization target, so it colours no ring. An
    unverified catalog is inventory, not work in its target state, so it fills
    a pending-inventory segment and leaves the scope's status alone.
    """
    roadmap = tmp_path / "blueprint/roadmap"

    def node(node_id: str, parent: str | None, **kwargs) -> Node:
        return Node(node_id, node_id.title(), roadmap / f"{node_id}.md", (), parent=parent, **kwargs)

    graph = Graph(
        tmp_path / "blueprint",
        {
            "roadmap": node("roadmap", None),
            "mixed": node("mixed", "roadmap"),
            "mixed/result": node("mixed/result", "mixed", declaration="theorem"),
            "mixed/note": node("mixed/note", "mixed"),
            "mixed/catalog": node("mixed/catalog", "mixed", catalog="module", statement_formalized=True),
            "prose": node("prose", "roadmap"),
            "prose/essay": node("prose/essay", "prose"),
        },
    )
    statuses = derive(graph)
    assert statuses["mixed/note"].key == "can_state"
    assert statuses["mixed/catalog"].key == "can_prove"

    complete = {view_node.id: view_node for view_node in full_view(graph, statuses).nodes}
    assert complete["mixed"].status_counts == (("can_state", 1), ("inventory_pending", 1))
    assert complete["mixed"].status_key == "can_state"
    assert complete["mixed/catalog"].status_counts == (("inventory_pending", 1),)
    assert complete["mixed/catalog"].status_key == "planned"
    assert complete["prose"].status_counts == ()
    assert complete["prose"].status_key == "planned"


def test_a_scope_counts_the_items_its_status_rows_list(tmp_path: Path) -> None:
    """A scope's item count is the sum of its status rows: a prose leaf is in
    neither, and a checked catalog is one item in its inventory row."""
    roadmap = tmp_path / "blueprint/roadmap"

    def node(node_id: str, parent: str | None, **kwargs) -> Node:
        return Node(node_id, node_id.title(), roadmap / f"{node_id}.md", (), parent=parent, **kwargs)

    graph = Graph(
        tmp_path / "blueprint",
        {
            "roadmap": node("roadmap", None),
            "mixed": node("mixed", "roadmap"),
            "mixed/result": node("mixed/result", "mixed", declaration="theorem"),
            "mixed/essay": node("mixed/essay", "mixed"),
            "mixed/catalog": node(
                "mixed/catalog",
                "mixed",
                catalog="module",
                statement_formalized=True,
                proof_formalized=True,
            ),
        },
    )
    scope = next(view_node for view_node in full_view(graph, derive(graph)).nodes if view_node.id == "mixed")

    assert scope.kind == "scope"
    assert scope.status_counts == (("can_state", 1), ("inventory_checked", 1))
    assert scope.item_count == sum(count for _, count in scope.status_counts) == 2


def test_a_scope_counts_its_statements_as_the_home_page_figure_does(tmp_path: Path) -> None:
    """A scope takes its least complete target's status, so it also counts its statements and those fully proved,
    as the book's "Fully proved" figure counts them, and the whole roadmap shows the figure's own numbers (#856); the
    map counts each part's results fully proved the same way.

    A not-ready leaf that declares nothing holds the status open but is no statement there, nor is a note or a
    catalog, and a Mathlib restatement that rests on unfinished work is a statement that is not fully proved.
    """
    roadmap = tmp_path / "blueprint/roadmap"

    def node(node_id: str, parent: str | None, *dependencies: str, **kwargs) -> Node:
        return Node(
            node_id, node_id.title(), roadmap / f"{node_id}.md", dependencies,
            statement_dependencies=dependencies, parent=parent, **kwargs,
        )

    proved = {"lean": "P.proved", "statement_formalized": True, "proof_formalized": True}
    graph = Graph(
        tmp_path / "blueprint",
        {
            "roadmap": node("roadmap", None),
            "intro": node("intro", "roadmap", "chapter/proved", declaration="lemma", mathlib=True),
            "chapter": node("chapter", "roadmap"),
            "chapter/proved": node("chapter/proved", "chapter", declaration="theorem", **proved),
            "chapter/open": node("chapter/open", "chapter", declaration="theorem"),
            "chapter/restated": node("chapter/restated", "chapter", "chapter/open", declaration="lemma", mathlib=True),
            "chapter/deferred": node("chapter/deferred", "chapter", not_ready=True),
            "chapter/note": node("chapter/note", "chapter"),
            "chapter/catalog": node("chapter/catalog", "chapter", catalog="module", **proved),
        },
    )
    statuses = derive(graph)
    assert statuses["chapter/restated"].key == "mathlib" and not statuses["chapter/restated"].fully_proved
    countable = _countable(graph)
    figure = (sum(statuses[node_id].fully_proved for node_id in countable), len(countable))
    assert figure == (2, 4)

    def counts(view_node: ViewNode) -> tuple[int | None, int | None]:
        return view_node.fully_proved_count, view_node.statement_count

    complete = {view_node.id: view_node for view_node in full_view(graph, statuses).nodes}
    assert counts(complete["roadmap"]) == figure
    assert counts(complete["chapter"]) == (1, 3)
    assert complete["chapter"].status_key == "not_ready"
    assert counts(complete["chapter/proved"]) == (None, None)

    site = tmp_path / "site"
    write_graph_data(graph, statuses, site, node_links=lambda page, ids: dict.fromkeys(ids, "book.html"))
    index = {entry["id"]: entry for entry in json.loads((site / "dependencies/index.json").read_text())["nodes"]}
    assert (index["roadmap"]["fully_proved"], index["roadmap"]["statements"]) == figure
    assert (index["chapter"]["fully_proved"], index["chapter"]["statements"]) == (1, 3)
    others = [entry for entry in index.values() if entry["kind"] != "scope"]
    assert not any("statements" in entry or "fully_proved" in entry for entry in others)
    # The map counts each part's results fully proved the same way, the restatement among those that are not.
    whole = json.loads((site / "dependencies/map/data/index.json").read_text())
    assert (whole["fully_proved"], whole["results"]) == figure
    parts = {region["id"]: region for region in whole["regions"]}
    assert (parts["chapter"]["fully_proved"], parts["chapter"]["results"]) == (1, 3)
    assert parts["chapter"]["status"] == {"can_state": 1, "fully_proved": 1, "mathlib": 1}


@pytest.mark.parametrize(
    ("source", "target"),
    (("roadmap", "chapter/result"), ("chapter/result", "roadmap")),
)
def test_roadmap_root_dependencies_have_nodes_in_the_full_view(
    tmp_path: Path,
    source: str,
    target: str,
) -> None:
    roadmap = tmp_path / "blueprint" / "roadmap"
    nodes = {
        "roadmap": Node("roadmap", "Roadmap", roadmap / "README.md", (), parent=None),
        "chapter": Node(
            "chapter",
            "Chapter",
            roadmap / "chapter/README.md",
            (),
            parent="roadmap",
            depth=1,
        ),
        "chapter/result": Node(
            "chapter/result",
            "Result",
            roadmap / "chapter/result.md",
            (source,),
            statement_dependencies=(source,),
            parent="chapter",
            depth=2,
            declaration="theorem",
        ),
    }
    if target == "roadmap":
        nodes["roadmap"] = Node(
            "roadmap",
            "Roadmap",
            roadmap / "README.md",
            (source,),
            statement_dependencies=(source,),
            parent=None,
        )
        nodes["chapter/result"] = Node(
            "chapter/result",
            "Result",
            roadmap / "chapter/result.md",
            (),
            parent="chapter",
            depth=2,
            declaration="theorem",
        )
    graph = Graph(tmp_path / "blueprint", nodes)
    statuses = derive(graph)

    complete = full_view(graph, statuses)
    assert set(complete.member_ids) == set(graph.nodes)
    assert {(edge.source, edge.target) for edge in complete.edges} == {(source, target)}
    chapter_node = next(node for node in complete.nodes if node.id == "chapter")
    assert chapter_node.kind == "scope"
    assert chapter_node.members == ("chapter",)
    assert chapter_node.status_key == statuses["chapter/result"].key


def test_full_view_preserves_every_fine_node_and_edge(tmp_path: Path) -> None:
    graph = _graph(tmp_path)
    view = full_view(graph, derive(graph))

    assert view.kind == "full"
    assert set(view.member_ids) == set(graph.nodes)
    assert sum(edge.dependency_count for edge in view.edges) == graph.edge_count
