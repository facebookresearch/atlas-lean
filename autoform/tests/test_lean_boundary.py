"""The process boundary that a review can miss.

No module in autoform_cli/ looks a program up on PATH or starts a process other
than Git or taskkill: Autoform runs no Lean or Lake of its own.
"""

from __future__ import annotations

import ast
from collections import Counter
from pathlib import Path

# Programs any module may start, named by the literal first element of the argument list.
# taskkill stops a Git command's process tree on Windows (claims.py).
_ANY_MODULE = {"git", "taskkill"}


def _starts_a_process(name: str) -> bool:
    """Whether a call to the dotted *name* starts a process or searches PATH."""
    module, _, function = name.partition(".")
    if module == "subprocess":
        return function in {"run", "Popen", "call", "check_call", "check_output", "getoutput", "getstatusoutput"}
    if module == "os":
        return function in {"system", "popen", "startfile"} or function.startswith(("exec", "spawn", "posix_spawn"))
    if module == "asyncio":
        return function.removeprefix("subprocess.") in {"create_subprocess_exec", "create_subprocess_shell"}
    return name in {"psutil.Popen", "pty.spawn", "shutil.which"}


def _process_starts(path: Path, where: str) -> list[tuple[int, str, str | None]]:
    """Each process start or PATH search in *path*: line, function, literal program name."""
    tree = ast.parse(path.read_text(encoding="utf-8"), where)
    imported = {}  # local name -> dotted name, so `from subprocess import Popen as P` resolves
    bound = [node.id for node in ast.walk(tree) if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store)]
    parameters = {node.arg for node in ast.walk(tree) if isinstance(node, ast.arg)}  # a caller binds these
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.partition(".")[0]
                imported[alias.asname or top] = alias.name if alias.asname else top
                bound.append(alias.asname or top)
        elif isinstance(node, ast.ImportFrom):
            for alias in node.names:
                if node.level == 0:
                    imported[alias.asname or alias.name] = f"{node.module}.{alias.name}"
                bound.append(alias.asname or alias.name)
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.ExceptHandler)):
            bound.append(node.name)
        elif isinstance(node, (ast.MatchAs, ast.MatchStar)):
            bound.append(node.name)
        elif isinstance(node, ast.MatchMapping):
            bound.append(node.rest)
    # A name bound once, to a list literal led by a literal program, and never a parameter, as in
    # `git = ["git", ...]` then `run([*git, ...])`.
    stores = Counter(bound)
    heads = {
        node.targets[0].id: node.value.elts[0]
        for node in ast.walk(tree)
        if isinstance(node, ast.Assign)
        and len(node.targets) == 1
        and isinstance(node.targets[0], ast.Name)
        and stores[node.targets[0].id] == 1
        and node.targets[0].id not in parameters
        and isinstance(node.value, (ast.List, ast.Tuple))
        and node.value.elts
        and isinstance(node.value.elts[0], ast.Constant)
        and isinstance(node.value.elts[0].value, str)
    }
    found = []
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        if isinstance(node.func, ast.Attribute) and node.func.attr in {"subprocess_exec", "subprocess_shell"}:
            found.append((node.lineno, f"loop.{node.func.attr}", None))  # an event loop's method, on any receiver
            continue
        parts, target = [], node.func
        while isinstance(target, ast.Attribute):
            parts.append(target.attr)
            target = target.value
        if not isinstance(target, ast.Name) or target.id not in imported:
            continue
        name = ".".join([imported[target.id], *reversed(parts)])
        if not _starts_a_process(name):
            continue
        command = node.args[0] if node.args else next((k.value for k in node.keywords if k.arg == "args"), None)
        first = command.elts[0] if isinstance(command, (ast.List, ast.Tuple)) and command.elts else None
        if isinstance(first, ast.Starred) and isinstance(first.value, ast.Name):
            first = heads.get(first.value.id)
        program = first.value if isinstance(first, ast.Constant) and isinstance(first.value, str) else None
        if any(
            k.arg == "executable"
            or (k.arg == "shell" and not (isinstance(k.value, ast.Constant) and k.value.value is False))
            for k in node.keywords
        ):
            program = None  # the program actually started is not the first list element
        found.append((node.lineno, name, program))
    return found


def test_no_module_starts_programs_other_than_git(repo_root: Path) -> None:
    found, git_runs = [], []
    for path in sorted((repo_root / "autoform_cli").rglob("*.py")):
        where = path.relative_to(repo_root).as_posix()
        for line, name, program in _process_starts(path, where):
            if name == "shutil.which" or program not in _ANY_MODULE:
                found.append(f"{where}:{line}: {name}({program or '...'})")
            elif program == "git":
                git_runs.append(where)
    # The scan must see the Git runs it allows, or a broken scanner would pass.
    assert "autoform_cli/_repository.py" in git_runs, (
        f"the scan sees no git run in autoform_cli/_repository.py, only in {sorted(set(git_runs))}; fix the scanner,"
        " or point this check at the module that now runs Git"
    )
    assert not found, (
        "no autoform_cli module may search PATH or start a program other than git or taskkill;"
        ' name the program as a literal, as in ["git", ...]:\n' + "\n".join(found)
    )
