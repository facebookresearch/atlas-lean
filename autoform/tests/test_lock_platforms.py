"""The committed lock installs on an Intel Mac without building any package from source.

The Linux CI matrix cannot observe that, so this test resolves the committed lock for that
platform.
"""

from __future__ import annotations

import shutil
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
UV = shutil.which("uv")

pytestmark = pytest.mark.skipif(UV is None, reason="uv is not available")


def _uv(*args: str) -> subprocess.CompletedProcess[str]:
    assert UV is not None
    # Use the interpreter running the tests, so uv neither searches for nor downloads one.
    command = [UV, *args, "--python", sys.executable]
    return subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=300, check=False)


def test_intel_macos_resolves_without_source_builds() -> None:
    result = _uv(
        "sync",
        "--locked",
        "--dry-run",
        "--no-build",
        "--no-cache",
        "--offline",
        "--no-install-project",
        # Pure Python, it installs from Git, so building it needs no toolchain.
        "--no-install-package",
        "literature-links",
        "--python-platform",
        "x86_64-apple-darwin",
    )
    assert result.returncode == 0, result.stderr
