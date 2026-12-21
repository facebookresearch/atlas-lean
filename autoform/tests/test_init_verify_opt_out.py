from __future__ import annotations

from pathlib import Path

import pytest
import yaml

from autoform_cli import scaffold as scaffold_module
from autoform_cli.scaffold import scaffold_project

_SOURCE = "https://example.test/autoform.git"
_REF = "1" * 40
_VERIFY = ".github/workflows/autoform-verify.yml"
_WORKFLOWS = Path(__file__).resolve().parents[1] / "autoform_cli" / "templates" / "github" / "workflows"
_STUB = scaffold_module._VERIFY_WORKFLOW_STUB


def _scaffold(project: Path, **kwargs):
    return scaffold_project(project, title="Opt Out", autoform_source=_SOURCE, autoform_ref=_REF, **kwargs)


def test_the_stub_keeps_the_verify_workflow_name_triggers_and_jobs() -> None:
    real = (_WORKFLOWS / "autoform-verify.yml").read_text(encoding="utf-8")
    stub = _STUB.decode("utf-8")

    # Parsed as GitHub would: a deploy or required check waits on the name, triggers and jobs.
    parsed, verify = yaml.safe_load(stub), yaml.safe_load(real.replace("{{", "").replace("}}", ""))
    surface = ("name", True, "permissions")  # PyYAML reads the `on` key as True.
    # The weekly run only renews the audit's replay record, which the stub has no use for.
    verify[True].pop("schedule")
    assert [parsed[key] for key in surface] == [verify[key] for key in surface]
    jobs = {job: (spec["name"], spec.get("needs")) for job, spec in verify["jobs"].items()}
    assert jobs == {"compile": ("compile", None), "audit": ("build", "compile")}
    assert {job: (spec["name"], spec.get("needs")) for job, spec in parsed["jobs"].items()} == jobs
    assert stub.startswith("# autoform: verify workflow turned off\n")
    assert "AUTOFORM" not in stub


@pytest.mark.parametrize(
    "edit",
    [
        lambda stub: b"# Kept off: our own CI builds the Lean.\n" + stub,
        lambda stub: stub.replace(b"turned off\n", b"turned off: our own CI builds the Lean \n", 1),
        lambda stub: b"\xef\xbb\xbf" + stub,
    ],
    ids=["comment-above", "reason-after", "byte-order-mark"],
)
def test_a_project_edit_around_the_marker_keeps_it_turned_off(tmp_path: Path, edit) -> None:
    project = tmp_path / "project"
    _scaffold(project, verify_workflow=False)
    path = project / _VERIFY
    path.write_bytes(edit(path.read_bytes()))
    edited = path.read_bytes()
    assert edited != _STUB

    result = _scaffold(project, force=True)

    assert _VERIFY in result.skipped
    assert path.read_bytes() == edited


@pytest.mark.parametrize(
    "line",
    [b"# autoform: verify workflow turned offline\n", b"name: x  # autoform: verify workflow turned off\n"],
    ids=["longer-word", "mid-line"],
)
def test_the_marker_text_inside_another_line_does_not_turn_it_off(tmp_path: Path, line: bytes) -> None:
    project = tmp_path / "project"
    _scaffold(project)
    path = project / _VERIFY
    path.write_bytes(line + path.read_bytes())

    result = _scaffold(project, force=True)

    assert _VERIFY in result.written
    assert result.verify_workflow_off is None


def test_deleting_the_stub_brings_the_verify_workflow_back(tmp_path: Path) -> None:
    project = tmp_path / "project"
    _scaffold(project, verify_workflow=False)
    (project / _VERIFY).unlink()
    fresh = tmp_path / "fresh"
    _scaffold(fresh)

    result = _scaffold(project)

    assert _VERIFY in result.written
    assert result.verify_workflow_off is None
    assert (project / _VERIFY).read_bytes() == (fresh / _VERIFY).read_bytes()


def test_opting_out_replaces_a_verify_workflow_already_there_and_nothing_else(tmp_path: Path) -> None:
    project = tmp_path / "project"
    _scaffold(project)
    readme = project / "blueprint" / "README.md"
    readme.write_text("# Edited\n", encoding="utf-8")

    result = _scaffold(project, verify_workflow=False)

    assert result.written == (_VERIFY,)
    assert (project / _VERIFY).read_bytes() == _STUB
    assert readme.read_text(encoding="utf-8") == "# Edited\n"
