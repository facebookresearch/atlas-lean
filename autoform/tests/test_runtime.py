from __future__ import annotations

import json
import pickle
from collections.abc import Callable
from dataclasses import FrozenInstanceError, replace
from pathlib import Path

import pytest

from autoform_cli import annotation_writer
from autoform_cli.annotations import article_revision
from autoform_cli.graph import Graph, Node, load_graph
from autoform_cli.runtime import (
    RUNTIME_AUTHORITY,
    RUNTIME_SCHEMA,
    RuntimeProjectionError,
    _validate_runtime,
    build_runtime_graph,
    load_runtime_graph,
    resolve_runtime_paths,
)
from tests.facts_fixture import annotated_text, write_annotated
from tests.unexaminable import unexaminable


def _article(
    project: Path,
    relative: str,
    *,
    title: str | None = None,
    prose: str = "A precise mathematical article.",
    statement_dependencies: tuple[str, ...] = (),
    proof_dependencies: tuple[str, ...] = (),
    sources: tuple[str, ...] = (),
    **metadata: str,
) -> Path:
    path = project / "blueprint" / "roadmap" / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    title = title or path.parent.name.title() if path.name.casefold() == "readme.md" else title or path.stem.title()
    lines = ["---", *(f"{key}: {value}" for key, value in metadata.items()), "---", "", f"# {title}", "", prose]
    if statement_dependencies:
        lines.extend(["", "## Depends on", "", *(f"- [dependency]({target})" for target in statement_dependencies)])
    if proof_dependencies:
        lines.extend(["", "## Proof depends on", "", *(f"- [dependency]({target})" for target in proof_dependencies)])
    if sources:
        lines.extend(["", "## Sources", "", *(f"- [source]({target})" for target in sources)])
    write_annotated(path, "\n".join(lines) + "\n")
    return path


def _project(tmp_path: Path) -> Path:
    project = tmp_path / "project"
    _article(project, "README.md", title="Roadmap")
    _article(project, "chapter/README.md", title="Chapter")
    _article(project, "chapter/section/README.md", title="Section")
    _article(
        project,
        "chapter/section/base.md",
        title="Base",
        article_id="af_000000000000000000000001",
        declaration="definition",
        statement="formalized",
        lean="Project.base",
        origin="background",
    )
    _article(
        project,
        "chapter/section/result.md",
        title="Result",
        article_id="af_000000000000000000000002",
        declaration="theorem",
        statement="formalized",
        proof="formalized",
        lean="Project.result Project.result_aux",
        mathlib="true",
        mathlib_declaration="Mathlib.Result, Mathlib.ResultAux",
        mathlib_file="Mathlib/Result.lean",
        origin="cited",
        statement_dependencies=("base.md",),
        proof_dependencies=("base.md",),
        sources=("https://example.invalid/paper",),
    )
    return project


def test_a_project_behind_a_link_that_cannot_be_read_projects_as_itself(
    tmp_path: Path, unreadable_link: Callable[[Path, Path | str], None]
) -> None:
    project = _project(tmp_path / "real")
    unreadable_link(tmp_path / "via", tmp_path / "real")

    assert load_runtime_graph(tmp_path / "via" / "project") == load_runtime_graph(project)


def test_a_project_whose_blueprint_is_a_link_that_cannot_be_read_projects_its_target(
    tmp_path: Path, unreadable_link: Callable[[Path, Path | str], None]
) -> None:
    project = _project(tmp_path)
    vault = project / "docs" / "vault"
    vault.parent.mkdir()
    (project / "blueprint").rename(vault)
    unreadable_link(project / "blueprint", vault)

    paths = resolve_runtime_paths(project)

    assert paths.blueprint_dir == vault.resolve()
    assert paths.blueprint_dir == load_graph(paths.blueprint_dir).blueprint_dir
    assert load_runtime_graph(project).nodes


def test_a_project_may_keep_its_blueprint_in_graph_but_not_in_both(tmp_path: Path) -> None:
    project = _project(tmp_path)
    before = load_runtime_graph(project)
    (project / "blueprint").rename(project / "graph")

    paths = resolve_runtime_paths(project)

    assert paths.project_root == project.resolve()
    assert paths.blueprint_dir == (project / "graph").resolve()
    assert resolve_runtime_paths(project / "graph") == paths
    moved = load_runtime_graph(project)
    assert [node.id for node in moved.nodes] == [node.id for node in before.nodes]
    assert moved.blueprint_path == "graph"

    (project / "blueprint" / "roadmap").mkdir(parents=True)
    with pytest.raises(RuntimeProjectionError, match="both blueprint/ and graph/"):
        resolve_runtime_paths(project)
    empty = tmp_path / "empty"
    empty.mkdir()
    with pytest.raises(RuntimeProjectionError, match="roadmap directory does not exist"):
        resolve_runtime_paths(empty)


def test_loads_identical_runtime_from_project_or_blueprint(tmp_path: Path) -> None:
    project = _project(tmp_path)

    from_project = load_runtime_graph(project)
    from_blueprint = load_runtime_graph(project / "blueprint")

    assert RUNTIME_SCHEMA == "autoform-runtime/v6"
    assert from_project == from_blueprint
    assert from_project.schema == RUNTIME_SCHEMA
    assert from_project.authority == RUNTIME_AUTHORITY
    assert from_project.blueprint_path == "blueprint"
    assert [node.id for node in from_project.nodes] == [
        "chapter",
        "chapter/section",
        "chapter/section/base",
        "chapter/section/result",
        "roadmap",
    ]
    assert from_project.article_count == 5
    assert from_project.formalizable_count == 2
    assert from_project.dispatchable_count == 2
    assert from_project.dependency_count == 1
    assert from_project.maximum_depth == 3
    assert from_project.nodes[0].as_dict()["catalog"] is None


def test_preserves_hierarchy_typed_dependencies_and_dispatchability(tmp_path: Path) -> None:
    runtime = load_runtime_graph(_project(tmp_path))
    chapter = runtime.get("chapter")
    base = runtime.get("chapter/section/base")
    result = runtime.get("chapter/section/result")

    assert chapter is not None and not chapter.formalizable and not chapter.dispatchable
    assert base is not None and base.dispatchable
    assert base.article_id == "af_000000000000000000000001"
    assert len(base.source_sha256) == 64
    assert base.status.state == "fully_proved"
    assert base.status.defined
    assert result is not None
    assert result.parent == "chapter/section"
    assert result.depth == 3
    assert result.statement_dependencies == ("chapter/section/base",)
    assert result.proof_dependencies == ("chapter/section/base",)
    assert result.dependencies == ("chapter/section/base",)
    assert result.assertions.statement_formalized
    assert result.assertions.proof_formalized
    assert not result.assertions.not_ready
    assert result.status.can_state
    assert result.status.can_prove
    assert result.status.proved
    assert result.status.fully_proved
    assert not result.status.defined
    assert result.dispatchable


def test_runtime_lists_informal_dependencies_apart_from_counted_ones(tmp_path: Path) -> None:
    project = _project(tmp_path)
    _article(
        project,
        "chapter/section/remark.md",
        title="Remark",
        prose="A remark.\n\n## Informally uses\n\n- [Result](result.md)",
        statement_dependencies=("base.md",),
    )

    runtime = load_runtime_graph(project)
    remark = runtime.get("chapter/section/remark")

    assert remark is not None
    assert remark.informal_dependencies == ("chapter/section/result",)
    assert remark.dependencies == ("chapter/section/base",)
    assert remark.as_dict()["informal_dependencies"] == ["chapter/section/result"]
    assert runtime.get("chapter/section/base").as_dict()["informal_dependencies"] == []
    assert runtime.dependency_count == 2


def test_runtime_exposes_a_settled_module_catalog_without_dispatching_it(tmp_path: Path) -> None:
    project = _project(tmp_path)
    ledger = project / "blueprint/sources/catalog.md"
    ledger.parent.mkdir(parents=True)
    ledger.write_text("# Catalog declarations\n", encoding="utf-8")
    _article(
        project,
        "chapter/catalog.md",
        title="Existing module",
        catalog="module",
        lean="Project.base",
        statement="formalized",
        proof="formalized",
        sources=("../../sources/catalog.md",),
    )

    catalog = load_runtime_graph(project).get("chapter/catalog")

    assert catalog is not None
    assert catalog.catalog == "module"
    assert catalog.as_dict()["catalog"] == "module"
    assert not catalog.formalizable
    assert not catalog.dispatchable
    assert catalog.status.state == "fully_proved"


@pytest.mark.parametrize("protocol", range(pickle.HIGHEST_PROTOCOL + 1))
def test_runtime_node_pickle_round_trip(tmp_path: Path, protocol: int) -> None:
    node = replace(load_runtime_graph(_project(tmp_path)).nodes[0], catalog="module")

    restored = pickle.loads(pickle.dumps(node, protocol=protocol))

    assert restored == node
    assert restored.catalog == "module"


def test_exposes_provenance_mathlib_and_lean_targets(tmp_path: Path) -> None:
    project = _project(tmp_path)

    runtime = load_runtime_graph(project)
    result = runtime.get("chapter/section/result")

    assert result is not None
    assert result.origin == "cited"
    assert result.source_targets == ("https://example.invalid/paper",)
    # autoform-runtime/v6 keeps source_file, always null.
    assert [target.as_dict() for target in result.lean_targets] == [
        {"declaration": "Project.result", "source_file": None},
        {"declaration": "Project.result_aux", "source_file": None},
    ]
    assert result.mathlib
    assert result.mathlib_declarations == ("Mathlib.Result", "Mathlib.ResultAux")
    assert result.mathlib_file == "Mathlib/Result.lean"


def test_serialization_is_deterministic_relative_and_deeply_immutable(tmp_path: Path) -> None:
    project = _project(tmp_path)
    runtime = load_runtime_graph(project)
    payload = runtime.as_dict()

    assert json.loads(runtime.to_json()) == payload
    assert runtime.to_json() == load_runtime_graph(project).to_json()
    base = next(node for node in payload["nodes"] if node["id"] == "chapter/section/base")
    assert base["article_id"] == "af_000000000000000000000001"
    assert base["source_sha256"] == runtime.get("chapter/section/base").source_sha256
    # The article revision digests the hash of its bytes and the facts its annotation holds.
    facts = annotation_writer.frontmatter_facts("base", annotated_text(project / "blueprint/roadmap/chapter/section/base.md"))
    assert base["article_revision"] == article_revision(base["source_sha256"], facts)
    assert str(tmp_path) not in runtime.to_json()
    assert all(not Path(node.article_path).is_absolute() for node in runtime.nodes)
    assert isinstance(runtime.nodes, tuple)
    assert isinstance(runtime.nodes[0].dependencies, tuple)
    with pytest.raises(FrozenInstanceError):
        runtime.schema = "changed"  # type: ignore[misc]
    with pytest.raises(FrozenInstanceError):
        runtime.nodes[0].title = "changed"  # type: ignore[misc]
    payload["nodes"][0]["title"] = "changed"  # type: ignore[index]
    assert runtime.nodes[0].title != "changed"


def test_revision_tracks_exact_articles_and_is_location_independent(tmp_path: Path) -> None:
    first_project = _project(tmp_path / "first")
    second_project = _project(tmp_path / "second")
    first = load_runtime_graph(first_project)
    second = load_runtime_graph(second_project)

    assert first.source_revision == second.source_revision
    article = first_project / "blueprint" / "roadmap" / "chapter" / "section" / "result.md"
    article.write_text(article.read_text(encoding="utf-8") + "\nMore exposition.\n", encoding="utf-8")

    changed = load_runtime_graph(first_project)
    assert changed.source_revision != first.source_revision


def test_runtime_refuses_an_article_edited_after_graph_load(tmp_path: Path) -> None:
    project = _project(tmp_path)
    graph = load_graph(project / "blueprint")
    article = project / "blueprint" / "roadmap" / "chapter" / "section" / "result.md"
    article.write_text(article.read_text(encoding="utf-8").replace("# Result", "# Edited"), encoding="utf-8")

    with pytest.raises(RuntimeProjectionError) as error:
        build_runtime_graph(graph, project_root=project)

    assert error.value.issues == (
        "chapter/section/result: the article changed after the graph was loaded; "
        "load the graph again, or retry after the project is idle",
    )
    assert load_runtime_graph(project).get("chapter/section/result").title == "Edited"  # type: ignore[union-attr]


def test_loading_is_read_only_and_never_creates_graph_json(tmp_path: Path) -> None:
    project = _project(tmp_path)
    before = {path.relative_to(project): path.read_bytes() for path in project.rglob("*") if path.is_file()}

    load_runtime_graph(project)

    after = {path.relative_to(project): path.read_bytes() for path in project.rglob("*") if path.is_file()}
    assert after == before
    assert not (project / "graph.json").exists()
    assert not (project / "blueprint" / "graph.json").exists()


def test_rejects_symlinked_roadmap_content_and_ambiguous_input(tmp_path: Path) -> None:
    project = _project(tmp_path)
    outside = tmp_path / "outside.md"
    outside.write_text("# Outside\n", encoding="utf-8")
    symlink = project / "blueprint" / "roadmap" / "linked.md"
    try:
        symlink.symlink_to(outside)
    except OSError:
        pytest.skip("symbolic links are unavailable")

    with pytest.raises(RuntimeProjectionError, match="symbolic link") as error:
        load_runtime_graph(project)
    assert str(tmp_path) not in str(error.value)

    ambiguous = tmp_path / "ambiguous"
    (ambiguous / "roadmap").mkdir(parents=True)
    (ambiguous / "blueprint" / "roadmap").mkdir(parents=True)
    with pytest.raises(RuntimeProjectionError, match="ambiguous"):
        resolve_runtime_paths(ambiguous)


@pytest.mark.parametrize(
    ("given", "examined", "follow_symlinks"),
    [("", "", False), ("", "", True), ("blueprint", "blueprint/roadmap", None), ("", "blueprint/roadmap", None)],
    ids=["its own entry", "the directory it names", "a blueprint's roadmap", "a project's roadmap"],
)
def test_a_path_that_cannot_be_examined_is_unreadable_on_every_python(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, given: str, examined: str, follow_symlinks: bool | None
) -> None:
    # From Python 3.14, pathlib's checks give False for a path they cannot examine, which said the
    # project or its roadmap did not exist. Before 3.14 they raised, which is still the answer.
    project = _project(tmp_path)
    unexaminable(monkeypatch, project / examined, follow_symlinks=follow_symlinks)

    with pytest.raises(PermissionError):
        resolve_runtime_paths(project / given)


def test_a_roadmap_that_cannot_be_examined_when_projected_is_unreadable_on_every_python(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _project(tmp_path)
    graph = load_graph(project / "blueprint")
    unexaminable(monkeypatch, project / "blueprint" / "roadmap")

    with pytest.raises(PermissionError):
        build_runtime_graph(graph, project_root=project)


def test_keeps_confined_parent_relative_sources_and_omits_the_rest(tmp_path: Path) -> None:
    project = _project(tmp_path)
    source = project / "blueprint" / "sources" / "paper.md"
    source.parent.mkdir(parents=True)
    source.write_text("# Paper\n", encoding="utf-8")
    result = project / "blueprint" / "roadmap" / "chapter" / "section" / "result.md"
    text = result.read_text(encoding="utf-8").replace(
        "https://example.invalid/paper",
        "../../../sources/paper.md",
    )
    result.write_text(text, encoding="utf-8")

    runtime = load_runtime_graph(project)
    assert runtime.get("chapter/section/result").source_targets == ("../../../sources/paper.md",)  # type: ignore[union-attr]

    # The projection leaves out each target it cannot represent and keeps the
    # rest, instead of refusing the project.
    mixed = "\n".join(
        f"- [source]({target})"
        for target in (
            "../../../../outside.md",
            "../../../sources/paper.md",
            "mailto:author@example.org",
            "https://[2001:db8::1/paper",
        )
    )
    result.write_text(text.replace("- [source](../../../sources/paper.md)", mixed), encoding="utf-8")
    node = load_runtime_graph(project).get("chapter/section/result")
    assert node is not None and node.source_targets == ("../../../sources/paper.md",)


@pytest.mark.parametrize(
    ("value", "expected"),
    [
        (r"Mathlib\Result.lean", "Mathlib/Result.lean"),
        ("/Mathlib/Result.lean", None),
        ("C:/Mathlib/Result.lean", None),
        # Neither is absolute on Windows, but neither names a path inside the project.
        (r"\Mathlib\Result.lean", None),
        ("C:Mathlib/Result.lean", None),
    ],
)
def test_projects_mathlib_file_only_as_a_portable_relative_path(
    value: str, expected: str | None, tmp_path: Path
) -> None:
    project = _project(tmp_path)
    annotation = project / "blueprint" / "links" / "mathlib" / "roadmap" / "chapter" / "section" / "result.jsonl"
    # The writer names a module with dots, so only an annotation written by hand gives its file such a path.
    module = json.dumps(value.removesuffix(".lean").replace("/", "."))
    annotation.write_text(annotation.read_text(encoding="utf-8").replace('"Mathlib.Result"', module), encoding="utf-8")

    node = load_runtime_graph(project).get("chapter/section/result")
    assert node is not None and node.mathlib_file == expected


def test_adapter_rejects_inconsistent_hand_built_graph_without_host_paths(tmp_path: Path) -> None:
    project = _project(tmp_path)
    canonical = load_graph(project / "blueprint")
    base = canonical.nodes["chapter/section/base"]
    invalid = Node(
        id=base.id,
        title=base.title,
        path=base.path,
        dependencies=("missing",),
        statement_dependencies=(),
        proof_dependencies=(),
        declaration=base.declaration,
    )
    graph = Graph(canonical.blueprint_dir, {invalid.id: invalid})

    with pytest.raises(RuntimeProjectionError) as error:
        build_runtime_graph(graph, project_root=project)

    assert error.value.issues == (
        "chapter/section/base: dependency does not name a runtime node: missing",
        "chapter/section/base: dependency union does not match typed dependencies",
    )
    assert str(tmp_path) not in str(error.value)


def test_adapter_never_dispatches_a_hand_built_catalog_with_a_declaration(tmp_path: Path) -> None:
    project = _project(tmp_path)
    canonical = load_graph(project / "blueprint")
    nodes = dict(canonical.nodes)
    base = nodes["chapter/section/base"]
    nodes[base.id] = replace(base, catalog="module")

    runtime = build_runtime_graph(Graph(canonical.blueprint_dir, nodes), project_root=project)

    assert not runtime.get(base.id).dispatchable


def test_runtime_validation_rejects_a_dispatchable_catalog(tmp_path: Path) -> None:
    runtime = load_runtime_graph(_project(tmp_path))
    nodes = tuple(
        replace(node, catalog="module") if node.id == "chapter/section/base" else node for node in runtime.nodes
    )

    with pytest.raises(RuntimeProjectionError, match="catalog node is dispatchable"):
        _validate_runtime(replace(runtime, nodes=nodes))


def test_adapter_rejects_a_hand_built_unknown_catalog_kind(tmp_path: Path) -> None:
    project = _project(tmp_path)
    canonical = load_graph(project / "blueprint")
    nodes = dict(canonical.nodes)
    roadmap = nodes["roadmap"]
    nodes[roadmap.id] = replace(roadmap, catalog="book")

    with pytest.raises(RuntimeProjectionError, match="runtime catalog kind is unsupported"):
        build_runtime_graph(Graph(canonical.blueprint_dir, nodes), project_root=project)


def _policy_project(tmp_path: Path, policy: str | None) -> Path:
    """`_project` plus an open theorem, a reduction proved from it, and a statement waiting on a gap."""
    project = _project(tmp_path)
    if policy is not None:
        _article(project, "README.md", title="Roadmap", open_statements=policy)
    theorem = {"declaration": "theorem", "statement": "formalized"}
    _article(project, "chapter/section/open.md", title="Open", lean="Project.open_thm", **theorem)
    _article(
        project,
        "chapter/section/reduction.md",
        title="Reduction",
        lean="Project.reduction",
        proof="formalized",
        proof_dependencies=("open.md",),
        **theorem,
    )
    _article(project, "chapter/section/gap.md", title="Gap", declaration="theorem")
    _article(
        project,
        "chapter/section/waiting.md",
        title="Waiting",
        lean="Project.waiting",
        proof_dependencies=("gap.md",),
        **theorem,
    )
    return project


def _status_payloads(project: Path) -> tuple[bool, dict[str, dict[str, object]]]:
    payload = json.loads(load_runtime_graph(project).to_json())
    return payload["open_statements"], {
        node["id"].removeprefix("chapter/section/"): node["status"] for node in payload["nodes"]
    }


def test_strict_runtime_readiness_comes_from_the_derived_status(tmp_path: Path) -> None:
    """Runtime readiness once ignored proof prerequisites that `work list` enforced."""
    open_statements, statuses = _status_payloads(_policy_project(tmp_path, None))

    assert open_statements is False
    reduction = statuses["reduction"]
    assert (reduction["state"], reduction["can_state"], reduction["can_prove"]) == ("proved", False, False)
    assert (reduction["assumes"], reduction["waiting_on"]) == ([], [])
    waiting = statuses["waiting"]
    assert (waiting["state"], waiting["can_state"], waiting["can_prove"]) == ("stated", False, False)
    assert waiting["waiting_on"] == ["chapter/section/gap"]
    assert all(status["assumes"] == [] for status in statuses.values())


def test_open_runtime_records_the_policy_and_what_each_proof_assumes(tmp_path: Path) -> None:
    open_statements, statuses = _status_payloads(_policy_project(tmp_path, "allowed"))

    assert open_statements is True
    reduction = statuses["reduction"]
    assert (reduction["state"], reduction["can_state"], reduction["can_prove"]) == ("conditional", True, True)
    assert reduction["assumes"] == ["chapter/section/open"]
    assert reduction["waiting_on"] == []
    assert not reduction["fully_proved"]
    waiting = statuses["waiting"]
    assert (waiting["state"], waiting["can_state"], waiting["can_prove"]) == ("stated", True, False)
    assert (waiting["assumes"], waiting["waiting_on"]) == ([], ["chapter/section/gap"])
    assert statuses["open"]["state"] == "can_prove"
    assert statuses["open"]["assumes"] == []


def test_runtime_assertions_record_a_retracted_statement(tmp_path: Path) -> None:
    project = _policy_project(tmp_path, "allowed")
    _article(
        project,
        "chapter/section/open.md",
        title="Open",
        declaration="theorem",
        statement="retracted",
        lean="Project.open_thm",
    )

    payload = json.loads(load_runtime_graph(project).to_json())
    nodes = {node["id"].removeprefix("chapter/section/"): node for node in payload["nodes"]}

    assert nodes["open"]["assertions"] == {
        "not_ready": False,
        "proof_formalized": False,
        "statement_formalized": False,
        "statement_retracted": True,
    }
    assert nodes["reduction"]["assertions"]["statement_retracted"] is False
    # The old declaration stays in the build, so the reduction still rests on it.
    assert nodes["reduction"]["status"]["assumes"] == ["chapter/section/open"]
