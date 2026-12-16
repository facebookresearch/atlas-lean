from __future__ import annotations

from pathlib import Path

from autoform_cli.graph import load_graph
from autoform_cli.status import derive
from autoform_cli.ui import graph_pages
from tests.facts_fixture import write_annotated


def _write_node(
    path: Path,
    title: str,
    dependencies: list[tuple[str, str]] | None = None,
    **metadata: str,
) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    if "formalized" in (metadata.get("statement"), metadata.get("proof")):
        # The graph rejects formalized work without a lean: name.
        metadata.setdefault("lean", f"Project.{path.stem}")
    properties = [*(f"{key}: {value}" for key, value in metadata.items())]
    lines = ["---", *properties, "---", "", f"# {title}"]
    if dependencies:
        lines.extend(["", "## Depends on", ""])
        lines.extend(f"- [{label}]({target})" for label, target in dependencies)
    write_annotated(path, "\n".join(lines) + "\n")


def test_the_legend_explains_readiness_without_naming_a_policy(tmp_path: Path) -> None:
    """Readiness depends on the project's policy, so the legend words it without naming one."""
    blueprint = tmp_path / "blueprint"
    _write_node(blueprint / "roadmap" / "stated.md", "Stated", declaration="theorem", statement="formalized")
    _write_node(blueprint / "roadmap" / "unstated.md", "Unstated", declaration="theorem")
    statuses = derive(load_graph(blueprint))

    legend = graph_pages.render_legend(statuses)

    assert [statuses[key].key for key in ("stated", "unstated")] == ["can_prove", "can_state"]
    assert "Statement is in Lean and nothing it needs is blocked, so the proof can start." in legend
    assert "Everything its statement uses is in Lean, so the statement can be written in Lean." in legend
