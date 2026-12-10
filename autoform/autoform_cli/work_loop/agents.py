"""Coding agents the loop runs without a terminal: Claude Code and Codex.

The agent gets the prompt on standard input, works in the worktree, and writes
its report file; it runs in a home of its own that holds its own login and no
other credential. Its JSON event stream is kept as the transcript, from which
:func:`parse_usage` reads turns, tokens and cost. A run cut short by a rate
limit is tried again after a pause with its session's id, in an agent directory
made again for that attempt, so nothing the backend kept of that session is
there; a run that works in a directory under the agent's own is not tried again.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import threading
import time
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from stat import S_ISREG

from .. import lean_probe
from . import workspace
from .gitops import GitError
from .sandbox import Sandbox

BACKENDS = ("claude", "codex")
_RATE_LIMIT = re.compile(r"\b429\b|rate.?limit|too many requests|overloaded|quota exceeded", re.IGNORECASE)
_RESUME_PROMPT = (
    "Continue the task exactly where you stopped: your previous turn was cut short by an API rate limit. "
    "Do not start again from scratch."
)


class AgentError(RuntimeError):
    pass


class Stopped(Exception):
    """The operator asked the worker to stop while an agent ran; ``usage`` is what the run had used by then."""

    def __init__(self, usage: Usage | None = None) -> None:
        super().__init__("stopped")
        self.usage = usage


@dataclass(frozen=True, slots=True)
class AgentSpec:
    backend: str
    model: str | None = None
    effort: str | None = None

    @property
    def label(self) -> str:
        return ":".join(part for part in (self.backend, self.model or "", self.effort or "") if part)


def parse_agent_spec(text: str) -> AgentSpec:
    """``claude``, ``codex:MODEL`` or ``claude:MODEL:EFFORT``; an empty field keeps the agent's default."""

    backend, _, rest = text.strip().partition(":")
    model, _, effort = rest.partition(":")
    if backend not in BACKENDS or ":" in effort:
        raise ValueError(f"agent {text!r}: expected claude[:MODEL[:EFFORT]] or codex[:MODEL[:EFFORT]]")
    return AgentSpec(backend, model or None, effort or None)


@dataclass(frozen=True, slots=True)
class Price:
    """Dollars per million tokens, to estimate what a Codex run cost."""

    input: float
    cached_input: float
    output: float
    cache_write: float | None = None


def parse_price(text: str) -> Price:
    """``input=2.5,cached=0.25,output=10[,write=3]``: dollars per million tokens; cache writes cost ``input``
    unless ``write`` says otherwise."""

    values: dict[str, float] = {}
    for part in text.split(","):
        key, _, value = part.partition("=")
        try:
            values[key.strip()] = float(value)
        except ValueError:
            raise ValueError(f"price {text!r}: expected input=N,cached=N,output=N[,write=N]") from None
    if not {"input", "cached", "output"} <= set(values) <= {"input", "cached", "output", "write"} or min(
        values.values()
    ) < 0:
        raise ValueError(f"price {text!r}: expected input=N,cached=N,output=N[,write=N]")
    return Price(values["input"], values["cached"], values["output"], values.get("write"))


@dataclass(slots=True)
class Usage:
    backend: str
    model: str | None = None
    exit_status: int | None = None
    seconds: float = 0.0
    turns: int = 0
    input_tokens: int = 0
    cached_input_tokens: int = 0
    cache_write_tokens: int = 0
    output_tokens: int = 0
    cost_usd: float | None = None
    session: str | None = None
    rate_limited: bool = False
    timed_out: bool = False
    error: str = ""
    segments: int = 0
    transcript: str = ""
    resumes: int = 0
    final_text: str = ""
    #: Each init event's ``tools`` and ``mcp_servers`` as Claude Code reported them (``None``: absent).
    inits: list[tuple[object, object]] = field(default_factory=list)
    #: Whether the last result event reports a run that finished without error.
    succeeded: bool = False

    def as_dict(self) -> dict[str, object]:
        return {
            "backend": self.backend, "model": self.model, "exit_status": self.exit_status,
            "seconds": round(self.seconds), "turns": self.turns, "input_tokens": self.input_tokens,
            "cached_input_tokens": self.cached_input_tokens, "output_tokens": self.output_tokens,
            "cost_usd": self.cost_usd, "rate_limited": self.rate_limited, "timed_out": self.timed_out,
            "error": self.error[-500:], "resumes": self.resumes, "transcript": self.transcript,
        }


# A review agent's only tools: it reads sources on the web, and nothing on the machine.
REVIEW_TOOLS = ("WebSearch", "WebFetch")


def agent_command(
    spec: AgentSpec,
    *,
    cwd: Path,
    resume: str | None = None,
    extra_args: Sequence[str] = (),
    budget_usd: float | None = None,
    restricted: bool = False,
) -> list[str]:
    """The command line that runs ``spec`` without a terminal, reading its prompt from standard input.

    ``restricted`` (a review) gives Claude Code web search and fetch as its only tools, with no shell, file tool,
    setting, hook, plugin, skill or MCP server, and none of ``extra_args``; Codex cannot be held to that.
    """

    if restricted:
        if spec.backend != "claude":
            raise AgentError("only Claude Code can run without local tools; a review needs it")
        tools = ",".join(REVIEW_TOOLS)
        command = ["claude", "-p", "--output-format", "stream-json", "--verbose", "--restricted", "--safe-mode",
                   "--tools", tools, "--allowedTools", tools, "--strict-mcp-config", "--disable-slash-commands",
                   "--permission-mode", "dontAsk"]
        if spec.model:
            command += ["--model", spec.model]
        if spec.effort:
            command += ["--effort", spec.effort]
        if budget_usd is not None:
            command += ["--max-budget-usd", f"{budget_usd:g}"]
        return command + (["--resume", resume] if resume else [])
    if spec.backend == "claude":
        command = ["claude", "-p", "--output-format", "stream-json", "--verbose", "--dangerously-skip-permissions",
                   # Its configuration directory is this run's own; no MCP server of the operator's loads.
                   "--strict-mcp-config"]
        if spec.model:
            command += ["--model", spec.model]
        if spec.effort:
            command += ["--effort", spec.effort]
        if budget_usd is not None:
            command += ["--max-budget-usd", f"{budget_usd:g}"]
        if resume:
            command += ["--resume", resume]
        return command + list(extra_args)
    command = ["codex", "exec", "--json", "--dangerously-bypass-approvals-and-sandbox", "--skip-git-repo-check"]
    command += ["--cd", str(cwd)]
    if spec.model:
        command += ["--model", spec.model]
    if spec.effort:
        command += ["--config", f'model_reasoning_effort="{spec.effort}"']
    command += list(extra_args)
    return command + (["resume", resume, "-"] if resume else ["-"])


_CREDENTIAL_VARIABLES = (
    "GH_TOKEN", "GITHUB_TOKEN", "GH_ENTERPRISE_TOKEN", "GITHUB_ENTERPRISE_TOKEN", "SSH_AUTH_SOCK", "SSH_AGENT_PID",
    "GIT_ASKPASS", "SSH_ASKPASS", "GIT_SSH", "GIT_SSH_COMMAND", "GIT_CONFIG_PARAMETERS", "GIT_CONFIG_COUNT",
)

# A variable whose name says it carries a secret. The checks' environment is an allowlist, so this is for the
# agent's, which keeps the operator's variables so that its own tools keep working.
_SECRET_NAME = re.compile(r"TOKEN|SECRET|PASSWORD|PASSWD|CREDENTIAL|API_?KEY|_KEYS?$", re.IGNORECASE)

# What one coding agent gets of its own: the variables that configure it, and the one file of the operator's
# home that holds its login. The other backend's are left behind, and so is the rest of its own directory:
# its settings, its history and its MCP servers are the operator's, not this run's.
_BACKEND_VARIABLES = {"claude": ("ANTHROPIC_", "CLAUDE_"), "codex": ("OPENAI_", "CODEX_")}
#: ``backend: (the login file under the operator's home, where the backend reads its configuration)``.
_BACKEND_LOGIN = {"claude": (".claude/.credentials.json", "CLAUDE_CONFIG_DIR", ".credentials.json"),
                  "codex": (".codex/auth.json", "CODEX_HOME", "auth.json")}

# What the checks on a change see of the environment: enough to find the programs they run, to read the
# locale, the certificates and the proxy, and to reach Lean's toolchain store. An allowlist, so a variable
# the operator's shell adds cannot carry a credential into a build.
_CHECK_VARIABLES = frozenset({
    "PATH", "USER", "LOGNAME", "LANG", "LANGUAGE", "LC_ALL", "LC_CTYPE", "TZ", "TERM",
    "SSL_CERT_FILE", "SSL_CERT_DIR", "REQUESTS_CA_BUNDLE", "CURL_CA_BUNDLE",
    "http_proxy", "https_proxy", "no_proxy", "all_proxy", "HTTP_PROXY", "HTTPS_PROXY", "NO_PROXY", "ALL_PROXY",
    "ELAN_HOME", "ELAN_TOOLCHAIN", "LEAN_NUM_THREADS",
})
# What agent_env sets so that Git and gh find no credentials; kept, since the checks run Git too.
_CHECK_SETTINGS = ("GH_CONFIG_DIR", "GIT_TERMINAL_PROMPT", "GIT_CONFIG_GLOBAL", "GIT_CONFIG_NOSYSTEM",
                   "GIT_SSH_COMMAND", "GIT_CONFIG_COUNT")
# What an agent needs beyond the checks' list: a shell, a terminal, and what its own runtime reads. An
# operator whose agent needs more (a cloud deployment's credentials, say) names it with --agent-env.
_AGENT_VARIABLES = _CHECK_VARIABLES | {
    "SHELL", "COLORTERM", "NODE_EXTRA_CA_CERTS", "NODE_OPTIONS", "NODE_PATH", "NPM_CONFIG_REGISTRY",
    "AUTOFORM_PLUGIN_ROOT", "CLAUDE_CODE_MAX_RETRIES",
}


# Configuration that can carry credentials: every `credential.*` key, and these last parts of an `http.*` key.
_CREDENTIAL_KEY_ENDS = ("extraheader", "cookiefile", "sslcert", "sslkey", "proxy")


class CredentialConfigError(GitError):
    """A checkout's configuration could not be read, so its credential settings cannot be emptied."""


def _credential_keys(checkout: Path) -> list[str]:
    """The configuration keys Git reads in ``checkout`` (its own and its worktree's) that can carry credentials,
    URL-scoped ones included. A failed read raises: an unread configuration is not one without credentials."""

    try:
        done = subprocess.run(
            ["git", "config", "--name-only", "--get-regexp", r"^(credential|http)\."], cwd=checkout,
            env={"PATH": os.environ.get("PATH", ""), "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull},
            capture_output=True, text=True, timeout=60, check=False,
        )
    except (OSError, subprocess.SubprocessError) as error:
        raise CredentialConfigError(f"cannot read the Git configuration of {checkout}: {error}") from error
    if done.returncode not in (0, 1):  # 1: no key matched
        raise CredentialConfigError(f"cannot read the Git configuration of {checkout}: {done.stderr.strip()[-500:]}")
    keys = {key.strip() for key in done.stdout.splitlines() if key.strip()}
    return sorted(key for key in keys
                  if key.startswith("credential.") or key.rsplit(".", 1)[-1].lower() in _CREDENTIAL_KEY_ENDS)


def agent_env(base: Mapping[str, str], *, scratch: Path,
              checkout: Path | Sequence[Path] | None = None) -> dict[str, str]:
    """The environment of the agent and of the checks run on its change: no GitHub token, an empty ``gh``
    configuration, no SSH agent or SSH transport, and Git reading neither the user's nor the system's
    configuration, with every credential setting of ``checkout`` (helpers, extra HTTP headers, cookie files,
    client certificates, proxies, URL-scoped ones included) emptied. This keeps credentials out of honest
    mistakes; it is not a sandbox."""

    env = {
        name: value for name, value in base.items()
        if name not in _CREDENTIAL_VARIABLES and not name.startswith(("GIT_CONFIG_KEY_", "GIT_CONFIG_VALUE_"))
    }
    empty = scratch / "no-gh"
    empty.mkdir(parents=True, exist_ok=True)
    gitconfig = scratch / "gitconfig"
    if not gitconfig.exists():
        gitconfig.write_text("", encoding="utf-8")
    env.update(GH_CONFIG_DIR=str(empty), GIT_TERMINAL_PROMPT="0", GIT_CONFIG_GLOBAL=str(gitconfig),
               GIT_CONFIG_NOSYSTEM="1", GIT_SSH_COMMAND="false")
    # Read after the repository's own configuration, these empty the credential settings a checkout may hold.
    places = [] if checkout is None else [checkout] if isinstance(checkout, Path) else list(checkout)
    keys = sorted({"credential.helper", "http.extraHeader", *(key for place in places for key in _credential_keys(place))})
    for index, key in enumerate(keys):
        env[f"GIT_CONFIG_KEY_{index}"], env[f"GIT_CONFIG_VALUE_{index}"] = key, ""
    env["GIT_CONFIG_COUNT"] = str(len(keys))
    env.setdefault("CLAUDE_CODE_MAX_RETRIES", "20")
    return env


def backend_env(base: Mapping[str, str], *, backend: str, scratch: Path, home_root: Path | None = None,
                extra: Sequence[str] = ()) -> dict[str, str]:
    """The environment one coding agent runs in: a named list of variables and its backend's own, a home of
    its own, and a configuration directory holding its login and nothing else.

    The agent is given text anyone can write (a pull request's comments, its reviews and its checks' logs)
    and runs with its permission prompts turned off, so what it can read matters as much as what the harness
    pushes. It gets a copy of the one file it cannot run without, its backend's login, and nothing else of
    the operator's: the rest of that directory — settings, history, MCP servers — stays behind, as do the
    GitHub, Git, SSH and cloud credentials and the other backend's login. Its settings are written again
    for each run, so nothing an earlier run left behind reaches the next. Nothing is ever written back to
    the operator's own files, so a login that expires is one the operator renews themselves; the loop is
    better given a key or a long-lived token (``claude setup-token``, ``OPENAI_API_KEY``) through
    ``--agent-env``. ``extra`` names the variables they asked to keep.

    The boundary is the sandbox the worker runs this environment in (:mod:`.sandbox`); this keeps the files
    themselves out of the agent's reach.
    """

    allowed = (*_BACKEND_VARIABLES.get(backend, ()), "GIT_CONFIG_KEY_", "GIT_CONFIG_VALUE_")
    wanted = set(extra)
    env = {name: value for name, value in base.items()
           if name in _AGENT_VARIABLES or name in _CHECK_SETTINGS or name in wanted or name.startswith(allowed)}
    # Under the agent's own root, which the loop makes again for every run.
    root = home_root or scratch
    if not os.path.lexists(root):
        root.mkdir(parents=True)
    # What is made inside it must be real directories: each component is checked with lstat and never
    # followed, so a link a run left in place of its home or configuration is refused, not written through.
    home = workspace.make_directories(root, f"home-{backend}")
    tmp = workspace.make_directories(home, "tmp")
    env["HOME"], env["TMPDIR"] = str(home), str(tmp)
    elan = env.get("ELAN_HOME") or (str(Path(base["HOME"]) / ".elan") if base.get("HOME") else "")
    if elan:
        env["ELAN_HOME"] = elan
    places = login_files(base, backend=backend, scratch=scratch, home_root=home_root)
    if places is not None:
        source, copy = places
        config = workspace.make_directories(home, copy.parent.name)
        # A copy, not a link: inside a sandbox a link would lead to a home that is not there, and a link
        # would let the agent write the operator's own file. Nothing goes back the other way.
        copy_login(source, copy)
        # A configuration of this run's own, written again for each run: a hook, an apiKeyHelper, a notify
        # command or a model provider an earlier run left behind does not reach the next one.
        if backend == "claude":
            _write(config / "settings.json", "{}\n")
            _write(home / ".claude.json", '{"hasCompletedOnboarding": true, "mcpServers": {}, "projects": {}}\n')
        else:
            _write(config / "config.toml", "")
        env[_BACKEND_LOGIN[backend][1]] = str(config)
    return env


def login_files(base: Mapping[str, str], *, backend: str, scratch: Path,
                home_root: Path | None = None) -> tuple[Path, Path] | None:
    """``(the operator's login file, the run's copy of it)`` for ``backend``; ``None`` for a backend with no
    such file, or where there is neither a home nor a configuration directory of the operator's to read it
    from. An operator who keeps that directory elsewhere (``CLAUDE_CONFIG_DIR``, ``CODEX_HOME``) is read
    there, as their own tools read it."""

    found = _BACKEND_LOGIN.get(backend)
    if found is None:
        return None
    login, variable, filename = found
    theirs = base.get(variable)
    if theirs:
        source = Path(theirs) / filename
    elif base.get("HOME"):
        source = Path(base["HOME"]) / login
    else:
        return None
    return source, (home_root or scratch) / f"home-{backend}" / f"{backend}-config" / filename


def copy_login(source: Path, copy: Path, *, limit: int = 1 << 20) -> str:
    """Copy the operator's login file for the agent to use; what was not copied, or ``""``.

    The file is opened without following a link and must be a regular file no larger than ``limit``: a link
    at either end would make this write somewhere else, or read a file that is not a login at all. Nothing
    is ever written back the other way — a token the agent renews lives and dies with the run.
    """

    try:
        handle = os.open(source, os.O_RDONLY | os.O_NOFOLLOW)
    except OSError as error:
        return f"{source.name}: {error.strerror or error}"
    try:
        stat = os.fstat(handle)
        if not S_ISREG(stat.st_mode):
            return f"{source.name}: not a regular file"
        if stat.st_size > limit:
            return f"{source.name}: {stat.st_size} bytes, more than a login file holds"
        data = os.read(handle, limit)
    finally:
        os.close(handle)
    copy.unlink(missing_ok=True)  # never write through a link the agent left behind
    with open(os.open(copy, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600), "wb") as out:
        out.write(data)
    return ""


def _write(path: Path, text: str) -> None:
    """Write a configuration file of the run's own, replacing whatever is there and following no link."""

    workspace.write_text(path, text)


def check_env(base: Mapping[str, str], *, scratch: Path, checkout: Path | Sequence[Path] | None = None,
              home_root: Path | None = None) -> dict[str, str]:
    """The environment the checks on a change run in: the change's own code runs here, so it holds nothing
    that can act as the operator.

    :func:`agent_env` drops the variables that name GitHub tokens and SSH agents but keeps the operator's
    home, where the files behind them live: ``~/.config/gh``, ``~/.git-credentials``, ``~/.ssh``, a coding
    agent's own login. The checks build the change's Lean, which elaborates whatever its sources say, and run
    the profile's commands from its own copies, so they get an allowlist of variables and an empty home of
    their own in the worker's scratch directory instead. ``ELAN_HOME`` is carried over, the operator's
    ``~/.elan`` by default, so the toolchain the fresh home would hide is still found.

    This is the inner layer. What keeps the checks from reading that home by its absolute path is the
    sandbox they run in (:mod:`.sandbox`), which the loop refuses to do without unless the operator says so.
    """

    env = agent_env(base, scratch=scratch, checkout=checkout)
    # Under the checks' own root, which the loop makes again for every verification; `scratch` holds what
    # only the loop writes (the empty gh configuration, the Git configuration the checks read).
    home = (home_root or scratch) / "check-home"
    (home / "tmp").mkdir(parents=True, exist_ok=True)
    elan = env.get("ELAN_HOME") or (str(Path(env["HOME"]) / ".elan") if env.get("HOME") else "")
    kept = {name: value for name, value in env.items()
            if name in _CHECK_VARIABLES or name in _CHECK_SETTINGS
            or name.startswith(("GIT_CONFIG_KEY_", "GIT_CONFIG_VALUE_"))}
    kept["HOME"], kept["TMPDIR"] = str(home), str(home / "tmp")
    if elan:
        kept["ELAN_HOME"] = elan
    return kept


def confined(usage: Usage, tools: Sequence[str] = REVIEW_TOOLS) -> bool:
    """Whether a restricted run is known to have had exactly ``tools`` and no MCP server, and finished: every init
    event it reported lists both, as expected, and it ended with a successful result. A diagnostic of the CLI's
    own report, not an OS boundary."""

    return (bool(usage.inits) and usage.exit_status == 0 and not usage.timed_out and usage.succeeded
            and all(isinstance(found, list) and sorted(map(str, found)) == sorted(tools) and len(found) == len(tools)
                    and servers == [] for found, servers in usage.inits))


def parse_usage(backend: str, transcript: Path, price: Price | None = None) -> Usage:
    """Turns, tokens, cost and session of every session segment in a transcript.

    Claude Code reports a list-price cost that is cumulative over a resumed
    session, so the largest figure is taken. Codex reports tokens only; with a
    ``price`` they are turned into dollars, else the cost stays unknown.
    """

    usage = Usage(backend=backend, transcript=str(transcript))
    try:
        text = transcript.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return usage
    codex_failed = ""
    for line in text.splitlines():
        try:
            event = json.loads(line)
        except ValueError:
            continue
        if not isinstance(event, dict):
            continue
        kind = event.get("type")
        if backend == "claude" and kind == "system" and event.get("subtype") == "init":
            usage.inits.append((event.get("tools"), event.get("mcp_servers")))
        if backend == "claude" and kind == "result":
            tokens = event.get("usage") or {}
            usage.segments += 1
            cost = event.get("total_cost_usd")
            if isinstance(cost, (int, float)):
                usage.cost_usd = round(max(usage.cost_usd or 0.0, float(cost)), 4)
            usage.turns += int(event.get("num_turns") or 0)
            usage.input_tokens += int(tokens.get("input_tokens") or 0) + int(tokens.get("cache_creation_input_tokens") or 0)
            usage.cached_input_tokens += int(tokens.get("cache_read_input_tokens") or 0)
            usage.output_tokens += int(tokens.get("output_tokens") or 0)
            usage.session = event.get("session_id") or usage.session
            status = event.get("api_error_status")
            result_text = str(event.get("result") or "")
            usage.rate_limited = status == 429 or bool(event.get("is_error") and _RATE_LIMIT.search(result_text))
            usage.error = result_text[-1000:] if event.get("is_error") else ""
            usage.final_text = result_text
            usage.succeeded = event.get("subtype") == "success" and event.get("is_error") is False
        elif backend == "codex":
            if kind == "thread.started":
                usage.session = event.get("thread_id") or usage.session
                usage.segments += 1
                codex_failed = ""
            elif kind == "turn.completed":
                tokens = event.get("usage") or {}
                usage.turns += 1
                usage.input_tokens += int(tokens.get("input_tokens") or 0)
                usage.cached_input_tokens += int(tokens.get("cached_input_tokens") or 0)
                usage.cache_write_tokens += int(tokens.get("cache_write_input_tokens") or 0)
                usage.output_tokens += int(tokens.get("output_tokens") or 0)
                codex_failed = ""
            elif kind == "item.completed" and (event.get("item") or {}).get("type") == "agent_message":
                usage.final_text = str((event.get("item") or {}).get("text") or "")
            elif kind in ("error", "turn.failed"):
                message = str(event.get("message") or (event.get("error") or {}).get("message") or event.get("error"))
                if kind == "turn.failed" or "retrying" not in message.lower():
                    codex_failed = message
    if backend == "codex":
        usage.rate_limited = bool(codex_failed and _RATE_LIMIT.search(codex_failed))
        usage.error = codex_failed[-1000:]
        # A run that reported no completed turn used tokens nobody counted: its cost stays unknown.
        if price is not None and usage.turns:
            fresh = max(0, usage.input_tokens - usage.cached_input_tokens - usage.cache_write_tokens)
            write = price.input if price.cache_write is None else price.cache_write
            usage.cost_usd = round(
                (fresh * price.input + usage.cached_input_tokens * price.cached_input + usage.cache_write_tokens * write
                 + usage.output_tokens * price.output) / 1e6,
                4,
            )
    return usage


class AgentRunner:
    """Runs agents one at a time for a worker, and stops the running one when asked."""

    def __init__(self, *, env: Mapping[str, str], scratch: Path, checkout: Path | None = None,
                 home_root: Path | None = None, prepare: Callable[[], object] | None = None,
                 reap: Callable[[], object] | None = None,
                 extra_args: Mapping[str, Sequence[str]] | None = None, extra_env: Sequence[str] = (),
                 box: Sandbox | None = None,
                 price: Price | None = None, max_resumes: int = 4, resume_pause: float = 180.0,
                 sleep: Callable[[float], object] | None = None) -> None:
        self.env = agent_env(env, scratch=scratch, checkout=checkout)
        self.scratch = scratch
        #: Where the agent's home and configuration go: its own root, made again before every attempt.
        self.home_root = home_root or scratch
        #: What makes it again. Every attempt starts from a directory the agent did not leave behind: a
        #: resumed one too, since a run that replaced its home with a link would otherwise be followed.
        self.prepare = prepare or (lambda: workspace.fresh_directory(self.home_root))
        #: What stops whatever a run left behind, before the next attempt's directory is made again.
        self.reap = reap or (lambda: None)
        self.extra_env = tuple(extra_env)
        #: How the agent is confined; ``None`` runs it as the operator, which only an operator may choose.
        self.box = box
        self.extra_args = {backend: tuple(args) for backend, args in (extra_args or {}).items()}
        self.price = price
        self.max_resumes = max_resumes
        self.resume_pause = resume_pause
        self._wake = threading.Event()
        # The pause before resuming a rate-limited session ends early when the worker is stopped.
        self.sleep = sleep or self._wake.wait
        self._session: lean_probe.Session | None = None
        # Reentrant: the stop request can come from a signal handler while this thread holds it.
        self._lock = threading.RLock()
        self._stopping = False

    def stop(self) -> None:
        """Stop the running agent and everything it started; later runs raise :class:`Stopped`."""

        with self._lock:
            self._stopping = True
            session = self._session
        self._wake.set()
        if session is not None:
            lean_probe.end_session(session)

    def run(self, spec: AgentSpec, prompt: str, *, cwd: Path, transcript: Path, timeout: float,
            budget_usd: float | None = None, restricted: bool = False) -> Usage:
        transcript.parent.mkdir(parents=True, exist_ok=True)
        if restricted:
            transcript.unlink(missing_ok=True)
        transcript.with_suffix(".prompt.md").write_text(prompt, encoding="utf-8")
        start = time.monotonic()
        session: str | None = None
        text = prompt
        usage = Usage(backend=spec.backend, model=spec.model, transcript=str(transcript))
        # A run that works in a directory under the agent's own (a review, a triage, the repair of a pull
        # request's text) is never resumed: that directory cannot be made again without removing the run's
        # own working directory, and a resumed attempt would meet whatever the one before left in it. A
        # rate-limited one ends, and the worker backs off as it does after any rate-limited run.
        own_directory = Path(cwd).is_relative_to(self.home_root)
        for attempt in range(self.max_resumes + 1):
            if self._stopping:
                raise Stopped(usage if attempt else None)
            left = timeout - (time.monotonic() - start)
            if left <= 0:
                usage.timed_out = True
                break
            command = agent_command(spec, cwd=cwd, resume=session, extra_args=self.extra_args.get(spec.backend, ()),
                                    budget_usd=budget_usd, restricted=restricted)
            # Its directory is made again before every attempt, a resumed one included — unless this run
            # works in a directory the caller made there, which the caller made just now and which is never
            # resumed. What the attempt before left running is stopped first, so nothing of it can put a
            # link back between the remake and the writes that follow.
            if not own_directory:
                self.reap()
                self.prepare()
            env = backend_env(self.env, backend=spec.backend, scratch=self.scratch, home_root=self.home_root,
                              extra=self.extra_env)
            status = self._run_once(command if self.box is None else self.box.wrap(command, cwd=cwd), text,
                                     cwd=cwd, transcript=transcript, timeout=left, env=env)
            usage = parse_usage(spec.backend, transcript, self.price)
            usage.model, usage.exit_status, usage.resumes = spec.model, status, attempt
            if self._stopping:
                raise Stopped(usage)
            if status is None:
                usage.timed_out = True
                break
            # A restricted run is never resumed: each run is judged on its own transcript. Nor is one in the
            # agent's own directory (above).
            if (restricted or own_directory or not usage.rate_limited or not usage.session
                    or attempt == self.max_resumes):
                break
            session, text = usage.session, _RESUME_PROMPT
            self.sleep(min(self.resume_pause * (attempt + 1), max(0.0, timeout - (time.monotonic() - start))))
        usage.seconds = time.monotonic() - start
        return usage

    def _run_once(self, command: list[str], text: str, *, cwd: Path, transcript: Path, timeout: float,
                  env: Mapping[str, str] | None = None) -> int | None:
        stderr_path = transcript.with_suffix(".stderr")
        with open(transcript, "a", encoding="utf-8") as out, open(stderr_path, "a", encoding="utf-8") as err:
            try:
                session = lean_probe.start_session(command, cwd=cwd, env=dict(self.env if env is None else env),
                                                   stdin=subprocess.PIPE, stdout=out, stderr=err)
            except OSError as error:
                raise AgentError(f"cannot run {command[0]}: {error}") from error
            process = session.process
            with self._lock:
                self._session = session
            try:
                try:
                    # One deadline covers handing over the prompt and the run.
                    process.communicate(input=text, timeout=timeout)
                except subprocess.TimeoutExpired:
                    return None
                except BrokenPipeError:
                    process.wait(timeout=timeout)
                return process.returncode
            finally:
                # Also ends whatever the agent left running, such as a background shell.
                lean_probe.end_session(session)
                with self._lock:
                    self._session = None


def read_report(path: Path) -> dict[str, object]:
    """The agent's report, or a failed status saying why it cannot be read.

    The agent writes this file, so it is read without following a link and with its parents checked: a run
    that replaced it, or the directory holding it, with a link to somewhere else is reported, not followed.
    """

    try:
        data = json.loads(workspace.read_bytes(path).decode("utf-8"))
    except (OSError, ValueError, workspace.UnsafePath) as error:
        return {"status": "failed", "notes": f"no readable report at {path.name}: {error}"}
    if not isinstance(data, dict):
        return {"status": "failed", "notes": "the report is not a JSON object"}
    return data
