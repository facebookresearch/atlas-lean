from __future__ import annotations

import hashlib
import io
import json
import sys
from dataclasses import replace
from pathlib import Path

import pytest

from autoform_cli import __main__ as cli, work as work_module
from autoform_cli.annotations import article_revision
from autoform_cli.runtime import load_runtime_graph
from autoform_cli.work import WORK_SCHEMA, WorkError, list_ready_work, work_context
from tests.audit_fixture import _load_helper
from tests.unexaminable import unexaminable
from tests.work_fixture import _article, _edit, _project


def _revision(project: Path, node_id: str) -> str | None:
    """The article revision the work commands report for *node_id*: the loader's."""
    return next(node.article_revision for node in load_runtime_graph(project).nodes if node.id == node_id)


def test_lists_only_the_markdown_derived_ready_frontier(tmp_path: Path) -> None:
    frontier = list_ready_work(_project(tmp_path))

    assert WORK_SCHEMA == "autoform-work/v2"
    assert frontier.as_dict()["schema"] == WORK_SCHEMA
    assert [(item.node_id, item.phase, item.claim_target) for item in frontier.items] == [
        ("chapter/prove", "proof", "af_000000000000000000000003"),
        ("chapter/state", "statement", "af_000000000000000000000002"),
    ]


def test_context_accepts_durable_identity_and_reports_blockers(tmp_path: Path) -> None:
    project = _project(tmp_path)
    revision, ready = work_context(project, "af_000000000000000000000003")
    _, blocked = work_context(project, "chapter/blocked")

    assert len(revision) == 64
    assert ready.ready and ready.phase == "proof"
    assert len(ready.article_revision) == 64
    assert ready.article_path == "blueprint/roadmap/chapter/prove.md"
    assert ready.dependencies == ("chapter/base",)
    assert [target.as_dict() for target in ready.lean_targets] == [
        {"declaration": "Project.prove", "source_file": None}
    ]
    assert blocked.phase is None
    assert blocked.blockers == ("chapter/state",)


def test_proof_prerequisites_gate_both_phases(tmp_path: Path) -> None:
    project = _project(tmp_path)
    _article(
        project,
        "lemma.md",
        title="Lemma",
        metadata=[
            "article_id: af_000000000000000000000006",
            "declaration: lemma",
            "statement: formalized",
            "lean: Project.lemma",
        ],
        depends="base.md",
    )
    _article(
        project,
        "main.md",
        title="Main",
        metadata=[
            "article_id: af_000000000000000000000007",
            "declaration: theorem",
            "statement: formalized",
            "lean: Project.main",
        ],
        proof_depends="lemma.md",
    )
    _article(
        project,
        "corollary.md",
        title="Corollary",
        metadata=[
            "article_id: af_000000000000000000000008",
            "declaration: theorem",
        ],
        depends="base.md",
        proof_depends="lemma.md",
    )
    _article(
        project,
        "construction.md",
        title="Construction",
        metadata=[
            "article_id: af_00000000000000000000000a",
            "declaration: def",
        ],
        depends="base.md",
        proof_depends="lemma.md",
    )

    assert [(item.node_id, item.phase) for item in list_ready_work(project).items] == [
        ("chapter/lemma", "proof"),
        ("chapter/prove", "proof"),
        ("chapter/state", "statement"),
    ]
    for selector in ("chapter/main", "chapter/corollary", "chapter/construction"):
        _, item = work_context(project, selector)
        assert not item.ready and item.phase is None
        assert item.blockers == ("chapter/lemma",)
        assert "chapter/lemma" in item.dependencies

    _edit(project, "lemma.md", "statement: formalized\n", "statement: formalized\nproof: formalized\n")
    phases = {item.node_id: item.phase for item in list_ready_work(project).items}
    assert phases["chapter/main"] == "proof"
    assert phases["chapter/corollary"] == "statement"
    assert phases["chapter/construction"] == "statement"
    assert "chapter/lemma" not in phases


def test_not_ready_leaves_and_containers_are_never_dispatched(tmp_path: Path) -> None:
    project = _project(tmp_path)
    _article(
        project,
        "placeholder.md",
        title="Placeholder",
        metadata=[
            "article_id: af_000000000000000000000005",
            "declaration: theorem",
            "not_ready: true",
        ],
        depends="base.md",
    )

    listed = {item.node_id for item in list_ready_work(project).items}
    _, placeholder = work_context(project, "chapter/placeholder")
    _, chapter = work_context(project, "af_0000000000000000000000c0")

    assert "chapter/placeholder" not in listed and "chapter" not in listed
    assert placeholder.phase is None and placeholder.blockers == ("roadmap:not-ready",)
    assert chapter.phase is None and chapter.blockers == ("roadmap:not-a-formalizable-leaf",)


def test_work_nodes_lists_the_pages_still_to_break_down(tmp_path: Path) -> None:
    project = _project(tmp_path)
    for name, title, number in (("zeta.md", "Zeta", 6), ("alpha.md", "Alpha", 5)):
        _article(
            project,
            name,
            title=title,
            metadata=[f"article_id: af_{number:024x}", "declaration: theorem", "not_ready: true"],
        )
    # A page marked not ready that Lean already states is no node to expand: its state is no longer not_ready.
    _article(
        project,
        "stated.md",
        title="Stated",
        metadata=[
            "article_id: af_000000000000000000000007",
            "declaration: theorem",
            "statement: formalized",
            "lean: Project.stated",
            "not_ready: true",
        ],
    )

    nodes = work_module.list_nodes_to_expand(project)

    assert nodes.source_revision == load_runtime_graph(project).source_revision
    assert [item.as_dict() for item in nodes.items] == [
        {"article_id": "af_000000000000000000000005", "article_path": "blueprint/roadmap/chapter/alpha.md",
         "node_id": "chapter/alpha", "title": "Alpha"},
        {"article_id": "af_000000000000000000000006", "article_path": "blueprint/roadmap/chapter/zeta.md",
         "node_id": "chapter/zeta", "title": "Zeta"},
    ]
    # Neither pool holds a node of the other.
    assert not {item.node_id for item in nodes.items} & {item.node_id for item in list_ready_work(project).items}


def test_work_nodes_cli_emits_stable_json_and_text(tmp_path: Path, capsys) -> None:
    project = _project(tmp_path)

    assert cli.main(["work", "nodes", str(project)]) == 0
    assert capsys.readouterr().out == "No pages to break down.\n"
    _article(
        project,
        "placeholder.md",
        title="Placeholder \x1b[31m",
        metadata=["article_id: af_000000000000000000000005", "declaration: theorem", "not_ready: true"],
    )

    assert cli.main(["work", "nodes", str(project), "--json"]) == 0
    captured = capsys.readouterr()
    assert captured.err == ""
    listed = json.loads(captured.out)
    assert set(listed) == {"items", "schema", "source_revision"}
    assert listed["schema"] == work_module.WORK_NODES_SCHEMA == "autoform-work-nodes/v1"
    assert listed["source_revision"] == load_runtime_graph(project).source_revision
    assert listed["items"] == [{
        "article_id": "af_000000000000000000000005", "article_path": "blueprint/roadmap/chapter/placeholder.md",
        "node_id": "chapter/placeholder", "title": "Placeholder \x1b[31m",
    }]

    assert cli.main(["work", "nodes", str(project)]) == 0
    text = capsys.readouterr().out
    assert text.startswith("expand: chapter/placeholder [af_000000000000000000000005] - Placeholder")
    assert "\x1b" not in text and text.isascii()


def test_finished_articles_and_containers_need_no_identity(tmp_path: Path) -> None:
    project = _project(tmp_path)
    _edit(project, "base.md", "article_id: af_000000000000000000000001\n", "")
    _edit(project, "README.md", "article_id: af_0000000000000000000000c0\n", "")

    assert [item.node_id for item in list_ready_work(project).items] == ["chapter/prove", "chapter/state"]
    _, base = work_context(project, "chapter/base")
    _, chapter = work_context(project, "chapter")
    assert base.phase is None and base.blockers == ()
    assert chapter.blockers == ("roadmap:not-a-formalizable-leaf",)


def test_article_revision_tracks_only_its_own_article(tmp_path: Path) -> None:
    project = _project(tmp_path)
    article = project / "blueprint/roadmap/chapter/state.md"
    facts = {"article_id": "af_000000000000000000000002", "declaration": "theorem"}
    _, before = work_context(project, "chapter/state")
    assert before.article_revision == article_revision(hashlib.sha256(article.read_bytes()).hexdigest(), facts)

    _edit(project, "prove.md", "A precise statement.", "A precise statement, now explained.")
    _, after_sibling = work_context(project, "chapter/state")
    assert after_sibling.article_revision == before.article_revision

    _edit(project, "state.md", "A precise statement.", "A sharper statement.")
    _, after_edit = work_context(project, "chapter/state")
    assert after_edit.article_revision == article_revision(hashlib.sha256(article.read_bytes()).hexdigest(), facts)
    assert after_edit.article_revision != before.article_revision


def test_frontier_requires_durable_identity_for_unfinished_leaves(tmp_path: Path) -> None:
    project = _project(tmp_path)
    _edit(project, "state.md", "article_id: af_000000000000000000000002\n", "")

    with pytest.raises(WorkError) as refused:
        list_ready_work(project)
    assert str(refused.value) == (
        "formalizable leaves need durable article_id metadata: chapter/state (give each one with `autoform links set "
        "blueprint <ARTICLE>`)"
    )
    _, context = work_context(project, "chapter/state")
    assert not context.ready
    assert context.blockers == ("roadmap:missing-article-id",)


def test_missing_identity_is_reported_before_not_ready(tmp_path: Path) -> None:
    project = _project(tmp_path)
    _edit(project, "state.md", "article_id: af_000000000000000000000002\n", "not_ready: true\n")

    with pytest.raises(WorkError, match="durable article_id"):
        list_ready_work(project)
    _, context = work_context(project, "chapter/state")
    assert context.blockers == ("roadmap:missing-article-id",)


def test_a_dependency_listed_in_both_sections_is_reported_once(tmp_path: Path) -> None:
    project = _project(tmp_path)
    _article(
        project,
        "twice.md",
        title="Twice",
        metadata=["article_id: af_000000000000000000000009", "declaration: theorem"],
        depends="state.md",
        proof_depends="state.md",
    )

    _, item = work_context(project, "chapter/twice")
    assert item.blockers == ("chapter/state",)


@pytest.mark.parametrize("field", ["source_sha256", "article_revision"])
def test_frontier_requires_article_revision_for_unfinished_leaves(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, field: str
) -> None:
    project = _project(tmp_path)
    runtime = load_runtime_graph(project)
    runtime_without_revision = replace(
        runtime,
        nodes=tuple(
            replace(node, **{field: None}) if node.id == "chapter/state" else node
            for node in runtime.nodes
        ),
    )
    monkeypatch.setattr(
        work_module,
        "load_runtime_graph",
        lambda *_args, **_kwargs: runtime_without_revision,
    )

    with pytest.raises(WorkError, match="durable article revision"):
        list_ready_work(project)
    _, context = work_context(project, "chapter/state")
    assert not context.ready
    assert context.blockers == ("roadmap:missing-article-revision",)


def test_work_cli_emits_stable_json(tmp_path: Path, capsys) -> None:
    project = _project(tmp_path)
    source_revision = load_runtime_graph(project).source_revision
    prove_revision = _revision(project, "chapter/prove")

    assert cli.main(["work", "list", str(project), "--json"]) == 0
    captured = capsys.readouterr()
    assert captured.err == ""
    frontier = json.loads(captured.out)
    assert set(frontier) == {"items", "open_statements", "schema", "source_revision"}
    assert frontier["schema"] == WORK_SCHEMA
    assert frontier["open_statements"] is False
    assert frontier["source_revision"] == source_revision
    assert [item["phase"] for item in frontier["items"]] == ["proof", "statement"]
    assert frontier["items"][0] == {
        "article_id": "af_000000000000000000000003",
        "article_path": "blueprint/roadmap/chapter/prove.md",
        "article_revision": prove_revision,
        "assumes": [],
        "blockers": [],
        "claim_target": "af_000000000000000000000003",
        "dependencies": ["chapter/base"],
        "lean_targets": [{"declaration": "Project.prove", "source_file": None}],
        "node_id": "chapter/prove",
        "open_statements": False,
        "phase": "proof",
        "ready": True,
        "revision": False,
        "source_targets": [],
        "state": "can_prove",
        "title": "Prove me",
    }

    assert cli.main(
        [
            "work",
            "context",
            "af_000000000000000000000002",
            str(project),
            "--json",
        ]
    ) == 0
    context = json.loads(capsys.readouterr().out)
    assert set(context) == {"item", "schema", "source_revision"}
    assert context["schema"] == WORK_SCHEMA
    assert context["source_revision"] == source_revision
    assert context["item"]["claim_target"] == "af_000000000000000000000002"
    assert len(context["item"]["article_revision"]) == 64

    assert cli.main(["work", "context", "chapter/blocked", str(project), "--json"]) == 0
    blocked = json.loads(capsys.readouterr().out)["item"]
    assert blocked["ready"] is False and blocked["phase"] is None
    assert blocked["blockers"] == ["chapter/state"]
    assert blocked["dependencies"] == ["chapter/state"]


def test_work_cli_context_reports_lean_targets_and_sources(tmp_path: Path, capsys) -> None:
    project = _project(tmp_path)
    article = project / "blueprint/roadmap/chapter/prove.md"
    article.write_text(
        article.read_text(encoding="utf-8") + "\n## Sources\n\n- [paper](https://example.invalid/paper)\n",
        encoding="utf-8",
    )
    command = ["work", "context", "af_000000000000000000000003", str(project)]

    assert cli.main([*command, "--json"]) == 0
    captured = capsys.readouterr()
    assert captured.err == ""
    item = json.loads(captured.out)["item"]
    assert item["lean_targets"] == [{"declaration": "Project.prove", "source_file": None}]
    assert item["source_targets"] == ["https://example.invalid/paper"]

    assert cli.main(command) == 0
    context = capsys.readouterr().out.splitlines()
    assert "Lean: Project.prove" in context
    assert "Sources: https://example.invalid/paper" in context


def test_work_cli_human_output_is_ascii_and_escapes_project_text(tmp_path: Path, capsys) -> None:
    project = _project(tmp_path)
    _edit(project, "state.md", "# State me", "# State me\x1b[2J")

    assert cli.main(["work", "list", str(project)]) == 0
    listed = capsys.readouterr().out
    listed.encode("ascii")
    assert "\x1b" not in listed
    assert "statement: chapter/state [af_000000000000000000000002] - State me\\x1b[2J" in listed.splitlines()

    assert cli.main(["work", "context", "chapter/state", str(project)]) == 0
    output = capsys.readouterr().out
    output.encode("ascii")
    assert "\x1b" not in output
    context = output.splitlines()
    assert "State me\\x1b[2J (chapter/state)" in context
    assert "Phase: statement" in context
    assert "Claim target: af_000000000000000000000002" in context
    assert "Dependencies: chapter/base" in context
    assert any(line.startswith("Article revision: ") and len(line) == 18 + 64 for line in context)
    assert any(line.startswith("Graph source revision: ") and len(line) == 23 + 64 for line in context)

    assert cli.main(["work", "context", "chapter/base", str(project)]) == 0
    assert "Phase: none (already formalized)" in capsys.readouterr().out.splitlines()

    assert cli.main(["work", "context", "chapter/blocked", str(project)]) == 0
    blocked = capsys.readouterr().out.splitlines()
    assert "Phase: not ready" in blocked
    assert "Blocked by: chapter/state" in blocked

    empty = tmp_path / "empty"
    _article(empty, "README.md", title="Chapter", metadata=[])
    assert cli.main(["work", "list", str(empty)]) == 0
    assert capsys.readouterr().out == "No ready formalization work.\n"


def test_work_cli_reports_errors_on_stderr_with_exit_2(
    tmp_path: Path, capsys, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _project(tmp_path)

    assert cli.main(["work", "context", "chapter/state.md", str(project)]) == 2
    assert capsys.readouterr().err.startswith("error: no article matches 'chapter/state.md'")

    for name in ("bad-one.md", "bad-two.md"):
        _article(project, name, title=name, metadata=["owner: me"])
    assert cli.main(["work", "list", str(project)]) == 2
    errors = capsys.readouterr().err.splitlines()
    assert len(errors) == 2 and all("unsupported frontmatter key 'owner'" in line for line in errors)

    for failure in (
        PermissionError(13, "Permission denied", "/private/secret/blueprint"),
        RuntimeError("Symlink loop from '/private/secret/blueprint'"),
    ):

        def unreadable(*_args, failure: Exception = failure, **_kwargs):
            raise failure

        monkeypatch.setattr(cli, "list_ready_work", unreadable)
        monkeypatch.setattr(cli, "work_context", unreadable)
        for arguments in (["list", str(project)], ["context", "chapter/state", str(project)]):
            assert cli.main(["work", *arguments]) == 2
            assert capsys.readouterr().err == "error: project or blueprint path cannot be read\n"


def test_work_cli_does_not_report_output_errors_as_unreadable_paths(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _project(tmp_path)

    class ClosedPipe(io.StringIO):
        def write(self, text: str) -> int:
            raise BrokenPipeError(32, "Broken pipe")

    monkeypatch.setattr(sys, "stdout", ClosedPipe())
    with pytest.raises(BrokenPipeError):
        cli.main(["work", "list", str(project)])
    with pytest.raises(BrokenPipeError):
        cli.main(["work", "assumptions", str(project)])


def test_work_cli_calls_a_project_it_cannot_examine_unreadable_on_every_python(
    tmp_path: Path, capsys, monkeypatch: pytest.MonkeyPatch
) -> None:
    # From Python 3.14, pathlib's checks give False for a path they cannot examine, as one below
    # a folder that cannot be searched, which said the project did not exist.
    project = _project(tmp_path)
    unexaminable(monkeypatch, project)

    assert cli.main(["work", "list", str(project)]) == 2
    assert capsys.readouterr().err == "error: project or blueprint path cannot be read\n"


def test_node_ids_cannot_impersonate_article_ids(tmp_path: Path, capsys) -> None:
    project = _project(tmp_path)
    (project / "blueprint/roadmap/af_000000000000000000000002.md").write_text(
        "# Impostor\n", encoding="utf-8"
    )

    assert cli.main(["work", "context", "af_000000000000000000000002", str(project)]) == 2
    assert "node id has the form of an article_id" in capsys.readouterr().err


def _policy_project(tmp_path: Path, policy: str | None) -> Path:
    """`_project` plus an open theorem, a reduction proved from it, and articles resting on them.

    *policy* is the `open_statements` value in `roadmap/README.md`; ``None``
    writes no roadmap page, so the project keeps the default strict policy.
    """
    project = _project(tmp_path)
    if policy is not None:
        (project / "blueprint/roadmap/README.md").write_text(
            f"---\nopen_statements: {policy}\n---\n\n# Roadmap\n", encoding="utf-8"
        )
    stated = ["declaration: theorem", "statement: formalized"]
    _article(
        project,
        "open.md",
        title="Open",
        metadata=["article_id: af_00000000000000000000000b", *stated, "lean: Project.open_thm Project.open_aux"],
        depends="base.md",
    )
    _article(
        project,
        "reduction.md",
        title="Reduction",
        metadata=["article_id: af_00000000000000000000000c", *stated, "proof: formalized", "lean: Project.reduction"],
        proof_depends="open.md",
    )
    _article(
        project,
        "uses.md",
        title="Uses",
        metadata=["article_id: af_00000000000000000000000d", *stated, "lean: Project.uses"],
        depends="open.md",
    )
    _article(
        project,
        "corollary.md",
        title="Corollary",
        metadata=["article_id: af_00000000000000000000000e", "declaration: theorem"],
        depends="reduction.md",
    )
    # The contract lists the upstream article, never open.
    _article(
        project,
        "upstream.md",
        title="Upstream",
        metadata=["declaration: theorem", "mathlib: true", "lean: Project.upstream"],
    )
    return project


def _blocked_articles(project: Path) -> None:
    """Add articles whose prerequisites block them differently under the two policies."""
    _article(
        project,
        "waits.md",
        title="Waits",
        metadata=["article_id: af_000000000000000000000010", "declaration: theorem"],
        depends="state.md",
        proof_depends="prove.md",
    )
    _edit(project, "waits.md", "- [dependency](prove.md)", "- [dependency](prove.md)\n- [dependency](state.md)")
    _article(
        project,
        "stuck.md",
        title="Stuck",
        metadata=[
            "article_id: af_000000000000000000000011",
            "declaration: theorem",
            "statement: formalized",
            "lean: Project.stuck",
        ],
        depends="blocked.md",
        proof_depends="prove.md",
    )
    _edit(project, "stuck.md", "- [dependency](prove.md)", "- [dependency](prove.md)\n- [dependency](state.md)")
    _article(
        project,
        "main.md",
        title="Main",
        metadata=[
            "article_id: af_000000000000000000000012",
            "declaration: theorem",
            "statement: formalized",
            "lean: Project.main",
        ],
        proof_depends="prove.md",
    )


def _blockers(project: Path) -> dict[str, tuple[str | None, tuple[str, ...]]]:
    selectors = ("chapter/waits", "chapter/stuck", "chapter/main")
    items = {selector: work_context(project, selector)[1] for selector in selectors}
    return {selector: (item.phase, item.blockers) for selector, item in items.items()}


def test_strict_blockers_list_unstated_statement_prerequisites_then_unproved_proof_ones(
    tmp_path: Path,
) -> None:
    project = _project(tmp_path)
    _blocked_articles(project)

    assert _blockers(project) == {
        "chapter/waits": (None, ("chapter/state", "chapter/prove")),
        "chapter/stuck": (None, ("chapter/blocked", "chapter/prove", "chapter/state")),
        "chapter/main": (None, ("chapter/prove",)),
    }


def test_open_blockers_wait_only_for_prerequisites_to_be_stated(tmp_path: Path) -> None:
    project = _project(tmp_path)
    (project / "blueprint/roadmap/README.md").write_text(
        "---\nopen_statements: allowed\n---\n\n# Roadmap\n", encoding="utf-8"
    )
    _blocked_articles(project)

    assert _blockers(project) == {
        # Unstated, so only its statement prerequisites can hold it back.
        "chapter/waits": (None, ("chapter/state",)),
        # Stated: prove is stated too, so only the unstated prerequisites remain.
        "chapter/stuck": (None, ("chapter/blocked", "chapter/state")),
        "chapter/main": ("proof", ()),
    }
    _, main = work_context(project, "chapter/main")
    assert main.assumes == ("chapter/prove",)
    assert "chapter/main" in {item.node_id for item in list_ready_work(project).items}


def test_open_work_holds_a_definition_until_its_proof_prerequisites_are_stated(tmp_path: Path) -> None:
    """A definition cannot land open, so its body needs every prerequisite's declaration."""
    project = _policy_project(tmp_path, "allowed")
    _article(
        project,
        "data.md",
        title="Data",
        metadata=["article_id: af_000000000000000000000013", "declaration: definition"],
        proof_depends="state.md",
    )

    _, data = work_context(project, "chapter/data")
    assert (data.phase, data.blockers) == (None, ("chapter/state",))
    assert "chapter/data" not in {item.node_id for item in list_ready_work(project).items}

    # An open statement is stated, so it is enough.
    _edit(project, "data.md", "- [dependency](state.md)", "- [dependency](open.md)")
    _, data = work_context(project, "chapter/data")
    assert (data.phase, data.blockers, data.assumes) == ("statement", (), ("chapter/open",))


def test_strict_work_text_is_unchanged(tmp_path: Path, capsys) -> None:
    project = _policy_project(tmp_path, None)
    revision = load_runtime_graph(project).source_revision
    uses = _revision(project, "chapter/uses")

    assert cli.main(["work", "list", str(project)]) == 0
    assert capsys.readouterr().out == (
        "statement: chapter/corollary [af_00000000000000000000000e] - Corollary\n"
        "proof: chapter/open [af_00000000000000000000000b] - Open\n"
        "proof: chapter/prove [af_000000000000000000000003] - Prove me\n"
        "statement: chapter/state [af_000000000000000000000002] - State me\n"
        "proof: chapter/uses [af_00000000000000000000000d] - Uses\n"
    )

    assert cli.main(["work", "context", "chapter/uses", str(project)]) == 0
    assert capsys.readouterr().out == (
        "Uses (chapter/uses)\n"
        "State: can_prove\n"
        "Phase: proof\n"
        "Claim target: af_00000000000000000000000d\n"
        "Article: blueprint/roadmap/chapter/uses.md\n"
        f"Article revision: {uses}\n"
        f"Graph source revision: {revision}\n"
        "Dependencies: chapter/open\n"
        "Lean: Project.uses\n"
    )


def test_open_work_text_names_the_policy_and_what_each_item_assumes(tmp_path: Path, capsys) -> None:
    project = _policy_project(tmp_path, "allowed")
    revision = load_runtime_graph(project).source_revision
    uses = _revision(project, "chapter/uses")

    assert cli.main(["work", "list", str(project)]) == 0
    assert capsys.readouterr().out == (
        "Open statements: allowed (a statement may land with a sorry proof)\n"
        "statement: chapter/corollary [af_00000000000000000000000e] - Corollary\n"
        "  assumes: chapter/open\n"
        "proof: chapter/open [af_00000000000000000000000b] - Open\n"
        "proof: chapter/prove [af_000000000000000000000003] - Prove me\n"
        "statement: chapter/state [af_000000000000000000000002] - State me\n"
        "proof: chapter/uses [af_00000000000000000000000d] - Uses\n"
        "  assumes: chapter/open\n"
    )

    assert cli.main(["work", "context", "chapter/uses", str(project)]) == 0
    assert capsys.readouterr().out == (
        "Uses (chapter/uses)\n"
        "State: can_prove\n"
        "Phase: proof\n"
        "Open statements: allowed\n"
        "Assumes: chapter/open\n"
        "Claim target: af_00000000000000000000000d\n"
        "Article: blueprint/roadmap/chapter/uses.md\n"
        f"Article revision: {uses}\n"
        f"Graph source revision: {revision}\n"
        "Dependencies: chapter/open\n"
        "Lean: Project.uses\n"
    )

    assert cli.main(["work", "context", "chapter/prove", str(project)]) == 0
    context = capsys.readouterr().out.splitlines()
    assert "Open statements: allowed" in context
    assert not any(line.startswith("Assumes:") for line in context)

    assert cli.main(["work", "list", str(project), "--json"]) == 0
    frontier = json.loads(capsys.readouterr().out)
    assert frontier["open_statements"] is True
    assert {item["node_id"]: item["assumes"] for item in frontier["items"]} == {
        "chapter/corollary": ["chapter/open"],
        "chapter/open": [],
        "chapter/prove": [],
        "chapter/state": [],
        "chapter/uses": ["chapter/open"],
    }
    assert all(item["open_statements"] is True for item in frontier["items"])


def test_open_work_list_names_the_policy_even_when_nothing_is_ready(tmp_path: Path, capsys) -> None:
    project = tmp_path / "project"
    _article(project, "README.md", title="Chapter", metadata=[])
    (project / "blueprint/roadmap/README.md").write_text(
        "---\nopen_statements: allowed\n---\n\n# Roadmap\n", encoding="utf-8"
    )

    assert cli.main(["work", "list", str(project)]) == 0
    assert capsys.readouterr().out == (
        "Open statements: allowed (a statement may land with a sorry proof)\n"
        "No ready formalization work.\n"
    )


def _contract_article(
    node_id: str,
    article_id: str | None,
    state: str,
    declarations: list[str],
    *,
    open_: bool = False,
    assumes: tuple[str, ...] = (),
    allowed: tuple[str, ...] = (),
) -> dict[str, object]:
    return {
        "allowed_open_declarations": list(allowed),
        "article_id": article_id,
        "assumes": list(assumes),
        "declarations": declarations,
        "id": node_id,
        "open": open_,
        "state": state,
    }


def test_work_assumptions_under_the_strict_policy_lists_articles_with_nothing_open(
    tmp_path: Path, capsys
) -> None:
    project = _policy_project(tmp_path, "forbidden")

    assert cli.main(["work", "assumptions", str(project), "--json"]) == 0
    output = capsys.readouterr().out
    contract = json.loads(output)
    assert output == json.dumps(contract, sort_keys=True, separators=(",", ":")) + "\n"
    assert contract == {
        "schema": work_module.ASSUMPTIONS_SCHEMA,
        "open_statements": False,
        "source_revision": load_runtime_graph(project).source_revision,
        "articles": [
            _contract_article("chapter/base", "af_000000000000000000000001", "fully_proved", ["Project.base"]),
            _contract_article(
                "chapter/open", "af_00000000000000000000000b", "can_prove", ["Project.open_thm", "Project.open_aux"]
            ),
            _contract_article("chapter/prove", "af_000000000000000000000003", "can_prove", ["Project.prove"]),
            _contract_article("chapter/reduction", "af_00000000000000000000000c", "proved", ["Project.reduction"]),
            _contract_article("chapter/upstream", None, "mathlib", ["Project.upstream"]),
            _contract_article("chapter/uses", "af_00000000000000000000000d", "can_prove", ["Project.uses"]),
        ],
    }

    assert cli.main(["work", "assumptions", str(project)]) == 0
    assert capsys.readouterr().out == "Open statements: forbidden\n"


def test_informal_links_leave_the_assumption_contract_unchanged(tmp_path: Path) -> None:
    project = _policy_project(tmp_path, "allowed")
    before = work_module.assumption_contract(project).as_dict()
    # Counted, prove's link would let it reach the open theorem; base's closes a
    # cycle through the open theorem, which check only warns about.
    for name, target in (("prove.md", "open.md"), ("corollary.md", "open.md"), ("base.md", "uses.md")):
        path = project / "blueprint/roadmap/chapter" / name
        text = path.read_text(encoding="utf-8")
        path.write_text(text + f"\n## Informally uses\n\n- [link]({target})\n", encoding="utf-8")

    after = work_module.assumption_contract(project).as_dict()

    assert after["source_revision"] != before["source_revision"]
    assert {**after, "source_revision": None} == {**before, "source_revision": None}
    _edit(project, "prove.md", "## Informally uses", "## Proof depends on")
    assert work_module.assumption_contract(project).as_dict()["articles"] != before["articles"]


def test_work_assumptions_under_the_open_policy_bounds_each_article(
    tmp_path: Path, capsys, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _policy_project(tmp_path, "allowed")
    open_declarations = ("Project.open_aux", "Project.open_thm")

    assert cli.main(["work", "assumptions", str(project), "--json"]) == 0
    contract = json.loads(capsys.readouterr().out)
    assert contract == {
        "schema": "autoform-assumptions/v1",
        "open_statements": True,
        "source_revision": load_runtime_graph(project).source_revision,
        "articles": [
            _contract_article("chapter/base", "af_000000000000000000000001", "fully_proved", ["Project.base"]),
            # Declarations keep their authored order; the allowance is sorted.
            _contract_article(
                "chapter/open",
                "af_00000000000000000000000b",
                "can_prove",
                ["Project.open_thm", "Project.open_aux"],
                open_=True,
                allowed=open_declarations,
            ),
            _contract_article(
                "chapter/prove",
                "af_000000000000000000000003",
                "can_prove",
                ["Project.prove"],
                open_=True,
                allowed=("Project.prove",),
            ),
            _contract_article(
                "chapter/reduction",
                "af_00000000000000000000000c",
                "conditional",
                ["Project.reduction"],
                assumes=("chapter/open",),
                allowed=open_declarations,
            ),
            _contract_article("chapter/upstream", None, "mathlib", ["Project.upstream"]),
            _contract_article(
                "chapter/uses",
                "af_00000000000000000000000d",
                "can_prove",
                ["Project.uses"],
                open_=True,
                assumes=("chapter/open",),
                allowed=(*open_declarations, "Project.uses"),
            ),
        ],
    }

    monkeypatch.chdir(project)
    assert cli.main(["work", "assumptions", "--json"]) == 0
    assert json.loads(capsys.readouterr().out) == contract

    assert cli.main(["work", "assumptions", str(project / "blueprint")]) == 0
    assert capsys.readouterr().out == (
        "Open statements: allowed\n"
        "open: chapter/open (Project.open_thm, Project.open_aux)\n"
        "open: chapter/prove (Project.prove)\n"
        "conditional: chapter/reduction assumes chapter/open\n"
        "open: chapter/uses (Project.uses) assumes chapter/open\n"
    )


@pytest.mark.parametrize("policy", ["forbidden", "allowed"])
def test_work_assumptions_keeps_a_retracted_theorem_while_its_lean_names_the_old_declaration(
    tmp_path: Path, capsys, policy: str
) -> None:
    """Roadmap retracts a statement but keeps `lean:`; the old sorry stays declared until Formalize restates it."""
    project = _policy_project(tmp_path, policy)
    _edit(project, "open.md", "statement: formalized\n", "statement: retracted\n")
    allowed = ("Project.open_aux", "Project.open_thm") if policy == "allowed" else ()

    assert cli.main(["work", "assumptions", str(project), "--json"]) == 0
    articles = {article["id"]: article for article in json.loads(capsys.readouterr().out)["articles"]}

    assert articles["chapter/open"] == _contract_article(
        "chapter/open",
        "af_00000000000000000000000b",
        "can_state",
        ["Project.open_thm", "Project.open_aux"],
        open_=policy == "allowed",
        allowed=allowed,
    )
    assert articles["chapter/reduction"]["state"] == ("conditional" if policy == "allowed" else "proved")
    assert articles["chapter/reduction"]["allowed_open_declarations"] == list(allowed)


def test_work_assumptions_does_not_open_a_never_stated_theorem_naming_a_draft_lean(tmp_path: Path, capsys) -> None:
    """A draft `lean:` name on a theorem that was never stated is no assumption, so CI rejects its sorry."""
    project = _policy_project(tmp_path, "allowed")
    _edit(project, "open.md", "statement: formalized\n", "")

    assert cli.main(["work", "assumptions", str(project), "--json"]) == 0
    articles = {article["id"]: article for article in json.loads(capsys.readouterr().out)["articles"]}

    assert articles["chapter/open"] == _contract_article(
        "chapter/open", "af_00000000000000000000000b", "can_state", ["Project.open_thm", "Project.open_aux"]
    )
    assert articles["chapter/reduction"] == _contract_article(
        "chapter/reduction", "af_00000000000000000000000c", "proved", ["Project.reduction"]
    )
    assert not any(
        name in article["allowed_open_declarations"]
        for article in articles.values()
        for name in ("Project.open_thm", "Project.open_aux")
    )


def test_work_assumptions_never_opens_a_pending_catalog(repo_root: Path, tmp_path: Path, capsys) -> None:
    """A stated, unproved catalog licenses no sorry, so nothing that rests on it assumes it."""
    project = _policy_project(tmp_path, "allowed")
    _article(
        project,
        "catalog.md",
        title="Module",
        metadata=["catalog: module", "statement: formalized", "lean: Project.reduction Project.listed"],
    )
    _article(
        project,
        "after.md",
        title="After",
        metadata=["declaration: theorem", "statement: formalized", "proof: formalized", "lean: Project.after"],
        proof_depends="catalog.md",
    )

    assert cli.main(["work", "assumptions", str(project), "--json"]) == 0
    output = capsys.readouterr().out
    articles = {article["id"]: article for article in json.loads(output)["articles"]}

    # The proved article owns the name both list, so the catalog keeps only its own.
    assert articles["chapter/catalog"] == _contract_article("chapter/catalog", None, "can_prove", ["Project.listed"])
    assert articles["chapter/after"] == _contract_article("chapter/after", None, "proved", ["Project.after"])

    contract = tmp_path / "contract.json"
    contract.write_text(output, encoding="utf-8")
    entries = _load_helper(repo_root).load_assumption_contract(contract)
    assert {entry.name for entry in entries if entry.is_open} == {
        "Project.open_aux",
        "Project.open_thm",
        "Project.prove",
        "Project.uses",
    }


def test_work_assumptions_reach_through_a_pending_catalog_as_through_a_proved_article(tmp_path: Path, capsys) -> None:
    """What rests on a catalog with `lean:` assumes the open statements the catalog rests on, never the catalog."""
    project = _policy_project(tmp_path, "allowed")
    _article(
        project,
        "catalog.md",
        title="Module",
        metadata=["catalog: module", "statement: formalized", "lean: Project.listed"],
        depends="open.md",
    )
    _article(
        project,
        "after.md",
        title="After",
        metadata=["declaration: theorem", "statement: formalized", "proof: formalized", "lean: Project.after"],
        proof_depends="catalog.md",
    )
    open_declarations = ("Project.open_aux", "Project.open_thm")

    assert cli.main(["work", "assumptions", str(project), "--json"]) == 0
    articles = {article["id"]: article for article in json.loads(capsys.readouterr().out)["articles"]}
    assert articles["chapter/catalog"] == _contract_article(
        "chapter/catalog", None, "can_prove", ["Project.listed"], assumes=("chapter/open",), allowed=open_declarations
    )
    assert articles["chapter/after"] == _contract_article(
        "chapter/after", None, "conditional", ["Project.after"], assumes=("chapter/open",), allowed=open_declarations
    )


def test_work_assumptions_under_the_strict_policy_lists_each_catalog_whole(tmp_path: Path, capsys) -> None:
    """Nothing is open under the strict policy, so a pending catalog keeps a name a proved article lists too."""
    project = _policy_project(tmp_path, "forbidden")
    _article(
        project,
        "catalog.md",
        title="Module",
        metadata=["catalog: module", "statement: formalized", "lean: Project.reduction Project.listed"],
    )

    assert cli.main(["work", "assumptions", str(project), "--json"]) == 0
    articles = {article["id"]: article for article in json.loads(capsys.readouterr().out)["articles"]}
    assert articles["chapter/catalog"] == _contract_article(
        "chapter/catalog", None, "can_prove", ["Project.reduction", "Project.listed"]
    )


def test_work_assumptions_leaves_a_name_a_pending_catalog_shares_open_through_its_owner(
    repo_root: Path, tmp_path: Path, capsys
) -> None:
    """The audit refuses a name both open and not open, so a pending catalog drops an open article's name."""
    project = _policy_project(tmp_path, "allowed")
    _article(
        project,
        "catalog.md",
        title="Module",
        metadata=["catalog: module", "statement: formalized", "lean: Project.open_thm Project.listed"],
    )
    helper = _load_helper(repo_root)
    contract = tmp_path / "contract.json"

    assert cli.main(["work", "assumptions", str(project), "--json"]) == 0
    output = capsys.readouterr().out
    articles = {article["id"]: article for article in json.loads(output)["articles"]}
    assert articles["chapter/catalog"]["declarations"] == ["Project.listed"]
    contract.write_text(output, encoding="utf-8")
    entries = helper.load_assumption_contract(contract)
    assert [(entry.article, entry.is_open) for entry in entries if entry.name == "Project.open_thm"] == [
        ("chapter/open", True)
    ]

    # A proved catalog that lists the name contradicts its open owner, and the audit still refuses it.
    _edit(project, "catalog.md", "statement: formalized\n", "statement: formalized\nproof: formalized\n")
    assert cli.main(["work", "assumptions", str(project), "--json"]) == 0
    contract.write_text(capsys.readouterr().out, encoding="utf-8")
    with pytest.raises(helper.AuditInputError, match="Project.open_thm is an open statement of chapter/open"):
        helper.load_assumption_contract(contract)


def test_work_assumptions_text_labels_only_conditional_articles_as_conditional(tmp_path: Path, capsys) -> None:
    """An unproved article that assumes something is not conditional."""
    project = _policy_project(tmp_path, "allowed")
    _article(
        project,
        "old.md",
        title="Old",
        metadata=["declaration: def", "statement: retracted", "lean: Project.old"],
        proof_depends="open.md",
    )

    assert cli.main(["work", "assumptions", str(project), "--json"]) == 0
    articles = {article["id"]: article for article in json.loads(capsys.readouterr().out)["articles"]}
    assert articles["chapter/old"] == _contract_article(
        "chapter/old",
        None,
        "can_state",
        ["Project.old"],
        assumes=("chapter/open",),
        allowed=("Project.open_aux", "Project.open_thm"),
    )

    # chapter/corollary assumes chapter/open too, but names no declaration and is not proved.
    assert cli.main(["work", "assumptions", str(project)]) == 0
    assert capsys.readouterr().out == (
        "Open statements: allowed\n"
        "unproved: chapter/old assumes chapter/open\n"
        "open: chapter/open (Project.open_thm, Project.open_aux)\n"
        "open: chapter/prove (Project.prove)\n"
        "conditional: chapter/reduction assumes chapter/open\n"
        "open: chapter/uses (Project.uses) assumes chapter/open\n"
    )


def test_work_flags_a_retracted_article_as_a_revision(tmp_path: Path, capsys) -> None:
    project = _policy_project(tmp_path, "allowed")
    _edit(project, "open.md", "statement: formalized\n", "statement: retracted\n")

    assert cli.main(["work", "list", str(project), "--json"]) == 0
    items = {item["node_id"]: item for item in json.loads(capsys.readouterr().out)["items"]}
    assert (items["chapter/open"]["phase"], items["chapter/open"]["revision"]) == ("statement", True)
    assert {node_id for node_id, item in items.items() if item["revision"]} == {"chapter/open"}

    assert cli.main(["work", "list", str(project)]) == 0
    lines = capsys.readouterr().out.splitlines()
    revision = "  revision: start from `autoform work impact`"
    opened = lines.index("statement: chapter/open [af_00000000000000000000000b] - Open")
    assert lines[opened + 1] == revision
    assert lines.count(revision) == 1

    for selector, flagged in (("chapter/open", True), ("chapter/prove", False)):
        assert cli.main(["work", "context", selector, str(project), "--json"]) == 0
        assert json.loads(capsys.readouterr().out)["item"]["revision"] is flagged
        assert cli.main(["work", "context", selector, str(project)]) == 0
        context = capsys.readouterr().out.splitlines()
        assert ("Revision: the statement was retracted; start from `autoform work impact`" in context) is flagged


def test_work_assumptions_reports_errors_on_stderr_with_exit_2(
    tmp_path: Path, capsys, monkeypatch: pytest.MonkeyPatch
) -> None:
    assert cli.main(["work", "assumptions", str(tmp_path / "missing")]) == 2
    assert capsys.readouterr().err == "error: project or blueprint directory does not exist\n"

    project = _policy_project(tmp_path, "maybe")
    assert cli.main(["work", "assumptions", str(project), "--json"]) == 2
    captured = capsys.readouterr()
    assert captured.out == ""
    assert captured.err == "error: roadmap:2: 'open_statements' accepts allowed or forbidden\n"

    for failure in (
        PermissionError(13, "Permission denied", "/private/secret/blueprint"),
        RuntimeError("Symlink loop from '/private/secret/blueprint'"),
    ):

        def unreadable(*_args, failure: Exception = failure, **_kwargs):
            raise failure

        monkeypatch.setattr(cli, "assumption_contract", unreadable)
        assert cli.main(["work", "assumptions", str(project)]) == 2
        assert capsys.readouterr().err == "error: project or blueprint path cannot be read\n"
