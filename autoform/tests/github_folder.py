"""A folder standing for github.com, for the tests of the commands that push (`autoform task claim`, `autoform
submission create`): git reaches its bare repositories through a fake ssh, at their GitHub addresses (https ones too,
which the tests' git configuration sends over ssh), so every fetch and push goes where the remotes' real addresses
say. Nothing reaches the network."""

from __future__ import annotations

import shlex
import subprocess
import sys
from pathlib import Path

import pytest

#: ssh, as git runs it (`ssh git@github.com "git-receive-pack 'owner/name.git'"`), serving the folder.
SSH = """\
import os, subprocess, sys

program, path = sys.argv[-1].split(" ", 1)
sys.exit(subprocess.call(["git", program.removeprefix("git-"), path.strip("'")], cwd=os.environ["GITHUB_FOLDER"]))
"""


def git(root: Path, *arguments: str) -> str:
    return subprocess.run(["git", *arguments], cwd=root, capture_output=True, text=True, check=True).stdout.strip()


def serve(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, *repositories: str) -> Path:
    """The folder, holding an empty bare repository for each of *repositories* (`owner/name`), with git pointed at it,
    reading no other configuration and committing as Alice."""
    folder, ssh, config = tmp_path / "github.com", tmp_path / "ssh.py", tmp_path / "gitconfig"
    ssh.write_text(SSH, encoding="utf-8")
    config.write_text('[url "git@github.com:"]\n\tinsteadOf = https://github.com/\n', encoding="utf-8")
    for name, value in {"GIT_CONFIG_GLOBAL": str(config), "GIT_CONFIG_NOSYSTEM": "1", "GIT_SSH_VARIANT": "simple",
                        "GIT_SSH_COMMAND": f"{shlex.quote(sys.executable)} {shlex.quote(str(ssh))}",
                        "GITHUB_FOLDER": str(folder), "GIT_AUTHOR_NAME": "Alice", "GIT_COMMITTER_NAME": "Alice",
                        "GIT_AUTHOR_EMAIL": "alice@example.invalid",
                        "GIT_COMMITTER_EMAIL": "alice@example.invalid"}.items():
        monkeypatch.setenv(name, value)
    for repository in repositories:
        git(tmp_path, "init", "-q", "--bare", "-b", "main", str(folder / f"{repository}.git"))
    return folder
