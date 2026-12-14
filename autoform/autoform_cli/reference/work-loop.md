# The work loop

`autoform work run` contributes to a Lean project unattended: it claims a ready
task, has a coding agent formalize it, checks the result itself, opens a pull
request, and follows the pull request's checks and reviews until a maintainer
could merge it; `work --loop` is short for `work run --loop`. A project's profile
can also have it queue its pull requests and review other people's. Bare
`autoform work` shows what it would do now, and `autoform work doctor` checks
what it needs. The [CLI reference](../README.md#work-run) gives the synopsis.

## Requirements and authority

The loop runs on Linux, confined ([below](#what-the-agent-and-the-checks-can-reach)); on macOS it refuses to
start, so run it in a Linux virtual machine or container. Set Git's `user.name` and `user.email`.
Sign in to `gh` with your PR account and to `claude` or `codex`.
In your Lean project clone (`origin` on GitHub, or pass `--repo OWNER/NAME`),
run `lake build` (`lake exe cache get` first for Mathlib).
`autoform work doctor [--json]` (`autoform-work-doctor/v1`) checks the `gh`
login and scopes, the Git identity, the agents on `PATH` (not their login), Lean
and `.lake`, the profile, your fork and the procedure the author agent follows,
`.agents/skills/atlas-solve-issue/SKILL.md` in the checkout, without which the
loop refuses to start, with each fix; it exits 1 only when a worker could not run.

Running it is your authority to push claims, branches and pull requests as
your `gh` account, and to spend on the agents. It pushes only branches under
the profile's prefix (`autoform-work/` by default) of your fork, which the
author job creates when you have none, or of `--fork OWNER/NAME`, with no tags;
it never pushes the base branch or the push repository's default branch, and a
repair only adds commits. It never merges, queues or dequeues, and labels only
its own pull requests. Each job writes only what is its own: the queue job runs
the project's read-only merge check and may comment, and the review job
comments on and reviews other people's pull requests. A finite pattern filter
refuses outgoing text that looks like a token or a private key; it scans
nothing else. `--dry-run` writes nothing to GitHub or the claim board: it
leaves the loop's pull requests alone, and stops each attempt before its first
push and each review before its claim, keeping the commit or text in
`workers/<id>/`.

## Rounds

Without `--loop` a worker does one round; with it, rounds repeat until a stop
(below). A round does one job, the first that applies, of those that `--only
KIND[,KIND]` and `--skip KIND[,KIND]` leave it: one job per round.

1. `fix`: maintain one of the loop's open pull requests, oldest first, one
   worker per pull request: answer a person's comment; merge the base branch
   into a conflicting branch; address the review bot's requested changes on the
   head; repair a failed check. Nothing changes a pull request in the merge
   queue; one that leaves it unmerged is an open pull request again.
2. `queue`, with `[merge] check`: check a merge-ready one, and hand it off ([Queueing](#queueing)).
3. `review`, with `[review] guide`: review someone else's ([Reviewing](#reviewing)).
4. `author`: below `--max-open-prs` (default 5), author a new task, and look
   after the loop's drafts whose attempt is gone (below).

A pull request is the loop's when you opened it against the base branch, its
body holds the loop's hidden `<!-- autoform-work {...} -->` marker, and its
branch is under the prefix on the repository the worker pushes to; each is
checked again on a fresh read before the worker acts. A GitHub error ends the
round, so an outage never reads as having nothing to do.

## An author attempt

1. **Pick.** The task list is the profile's task command, or
   `autoform work list --json` of the checkout. A task is free when no open
   pull request names its article id (a project's picker can be stricter), no
   claim holds it, and it did not fail on this machine in the last 7 days.
   Among the free tasks of the allowed phases, the worker tries them in a
   random order, so that independent operators rarely meet. With `--triage
   SPEC`, that agent first rates a task's feasibility from its statement, 1 to
   5, and only tasks rated at least `--min-score` (default 4) are attempted;
   every worker of the state directory reuses the scores.
2. **Claim.** One `autoform claim acquire` of the task's `claim_target`, on the
   claim board: `--claims-repo`, else the profile's `claims_repo`, else your
   fork. A refused claim moves on to the next task; a board that cannot be
   read ends the round. The board can be public, so a lease names the worker
   (below), never the machine; its note names the task and, once opened, the
   pull request. With `[pull_request] claim = "draft"`, the worker then pushes
   a branch whose only commit is an empty claim commit on the base branch's tip,
   opens a draft pull request naming the task, and closes it again when an
   older open pull request or claim issue takes the task: the first claim stands.
   Claim issues count while open and updated in the last 30 days. A row's
   `claim_branch` under `claim_branch_prefix` is the draft's branch, exactly.
3. **Prepare.** The worker's worktree, `workers/<id>/worktree` in the state
   directory, is reset to the base branch's tip. Its `.lake/packages` and its
   first `.lake/build` are copies of the checkout's (copy-on-write where the
   filesystem allows), never links, so its Lake cannot change the checkout's.
   For a proof task, the harness locates each target declaration, builds its
   module and records its statement facts.
4. **Agent.** The agent gets the [prompts](../work_loop/prompts/), the task
   item, the path of the repository's own procedure for one issue (above), and
   the profile's instructions, with `--claude-arg` or `--codex-arg` added to its
   command line. Its prompt carries text anyone can write, so it runs confined
   (below), with the network its model needs, in a home of its own holding a
   copy of its backend's login and a configuration written again for every run:
   no MCP server, no hook, none of your history. Nothing is written back to
   your own files, so a login that expires is one you renew yourself. Give the
   loop a scoped API key or a long-lived token instead, which you create: the
   loop creates none. Its backend's own variables reach the agent
   (`ANTHROPIC_API_KEY`, `CLAUDE_CODE_OAUTH_TOKEN` from `claude setup-token`,
   `OPENAI_API_KEY`); pass any other with `--agent-env`. Its environment is a named
   list of variables and its backend's own;
   `--agent-env NAME` keeps one more, which is how a Bedrock, Vertex or Azure
   deployment's credentials reach it, and `--agent-path PATH` leaves it a path
   its own install needs. Told never to commit or push, it writes a report:
   `done` with a title, a pull-request body and a commit message, or `blocked`
   with its evidence, as for a false or vacuous statement.
5. **Verify.** The checks build and run the change's own code, so they run
   confined too (below) and with no network, their environment a named list of
   variables and a home of their own. The harness
   checks, against the merge base: the change is
   not empty; added Lean lines, outside comments and literals, hold no
   `sorry`, `admit`, `axiom` declaration, `native_decide`, `implemented_by`,
   `unsafe` or `debug.skipKernelTC`; nothing imports a deleted module; the
   change leaves alone what decides the build, whose own copies the harness runs
   (a `lakefile`, `lake-manifest.json`, `lean-toolchain`, `scripts/`, `.lake/`,
   compared with case folded); the checks left the repository's own settings as
   they were, since a changed `config` or `info/attributes` would reach a later
   Git call of the loop's; every
   changed module builds; for a proof task, each target declaration is now a
   theorem whose elaborated statement and universe parameters equal the base's,
   whose statement uses the same project definitions with the same types and
   values, and whose axioms are only `propext`, `Classical.choice` and
   `Quot.sound` (private names compare by their user names, so moving a
   private definition or the placeholder is no change); and the profile's
   commands pass, leaving the tree as it was verified. A failure goes back to
   the agent twice at most.
6. **Publish.** The harness commits as you (with a `Co-authored-by` line naming
   the agent, unless `--no-co-author`), refuses a title or body that would take
   another task (judged by the base commit's `taken_module` and its directory,
   run in a process without credentials; a reword runs outside the worktree), commits
   exactly the tree it verified, runs the profile's publication check, reads the task list
   again and gives up if another pull request took the task, then pushes the
   branch create-only and opens a ready pull request. Its body is the agent's,
   then `Tasks: <article id>`, the profile's lines, `Autoform project:
   <owner>/<repo>/<blueprint>`, a line saying the loop opened it, and the marker.
   A branch pushed without its pull request is opened ten minutes later; until
   then it keeps its claim, its task is not attempted again, and the loop does
   not exit; only the operator and fork that pushed it reconcile it. A reply or
   notice whose response was lost is found by its marker, not posted twice.
   With a draft claim, a local ref (`refs/autoform-work/proof/<number>`) holds
   the verified commit until the fork has it; the worker records the claim
   commit, that commit and the checked title and body, then hands it in (below).

An attempt that stops before that releases its claim (retried until it
succeeds) and closes its unchanged draft with a fixed reason.

### Handing a draft in

One idempotent step, under the pull request's lock, decides from direct reads
(never a search), right after the attempt and each later round, whatever step
an error or crash stopped. Each write needs, on a read right before it, the
claim draft unchanged (claim commit, opening text) or the proof draft unchanged
(proof, recorded text): open, a draft, the loop's, on the base branch, not
queued, with the fork's branch at that commit too (else it waits). Text
compares exactly, but for CRLF and one final newline.

| Read shows | Record | Action |
| --- | --- | --- |
| the claim draft unchanged | none | the attempt failed: comment, read again, close |
| the claim draft unchanged | yes, branch at the claim | push the proof, leased (wait if it cannot be read here) |
| the claim draft unchanged | yes, branch at the proof | GitHub lags: wait |
| the proof, opening text | yes | set the recorded title and body |
| the proof draft unchanged | yes | run the picker, read again: an older claim, by number or GitHub's creation time, closes it (the proof stays); none marks it ready; anything else (no answer, the task no longer listed) waits |
| the proof, ready, recorded text | yes | record it ready (a ready-mark whose answer was lost) |
| anything else, before any write | | yours (`needs_operator`): write nothing |

After the loop's own write, a read that does not show the next state means
wait, never yours; an error leaves the draft open, and one with a record closes
only for an older claim. A journal whose draft (or pull request) was opened but
not answered is recovered only while it is unchanged; else it is yours.

## Following a pull request

Each round reads the loop's pull requests from GitHub, which is the source of
truth. The review bot's verdict is its latest approving or change-requesting
review of the head carrying one of the profile's markers. Its comments are never
taken for a person's, and an approval's text asks for nothing. When the base
branch requires checks, only those (by name, and by GitHub App where the rule
names one) and the review bot's count; the others are advisory, reported but
never repaired or waited for. Cancelled checks, checks waiting for a maintainer,
the review bot's and those failing on the base branch too are never repaired. A
repair is verified like an attempt, committed and pushed leased on the head it
started from, never force-pushed, and only while the pull request is still
open, at that head and out of the merge queue, read again just before, as a
person would: GitHub has no condition that makes the push and "not queued" one
step, so an entry in those seconds still loses its place. A pull request that
moved or was queued meanwhile waits for a later round, as does a reply; a park
is dropped and decided afresh. A merge of the base branch commits a merge; a
contested finding gets a reply.

After `--max-repairs` repair rounds (default 3) or 5 merges of the base
branch, the next repair parks the pull request instead: the loop says so in one
comment and changes nothing more on it. Answering a person is not a repair: the
loop answers while the pull request is not parked, and parks it when a comment
is unclear, asks for more than a change within its scope, or asks for a change
that does not pass, or when the publication check or the outgoing-text filter
withholds its reply. A parking comment gives a fixed reason, never local
output; the comments it answers count as handled once it is posted.

A pull request is merge-ready when it is not a draft, at least one check that
counts ran at its head and each passed (a queued re-run counts as running),
every check the base branch's rulesets or protection require has run, from the
GitHub App they name if they name one, the checks are those of the head commit,
the review bot (when the profile names one) approved the head, no person's
comment waits, and GitHub reports it mergeable. The loop then releases the
task's claim; the open pull request remains the task's public claim.

## Queueing

With `[merge] check`, a merge-ready loop pull request goes to that read-only
command, `{number}` and `{head}` filled in, run with your GitHub token, and
nothing else of your environment, from a clean checkout of the base branch's
tip (`base/` in the state directory), like the picker and publication check.
It must print a complete JSON verdict on that head: a boolean `ready` that
agrees with its `checks` (each a `name` and a boolean `ok`) and the `head` it
checked; anything else is no verdict. The loop never queues. For a fork's head,
when every failing check is named in `[merge] handoff` or marked
`provenance_only`, a login other than the author approved the head and no change
request stands, read again just before, it says once per head that a maintainer
can run the check and follow the fork hand-check procedure before queueing. It looks again
when the head or its reviews change, or after an hour; a head it saw leave the
merge queue unmerged waits for a new head or for you, as the dashboard says.

## Reviewing

With `[review] guide`, the files a review follows, a round with nothing to fix
or queue reviews one pull request against the base branch. A worker slot holds
one review claim at a time, as a reviewer works on nothing else meanwhile: it
reviews each new head and answers the author (a reply or an updated verdict)
until the pull request closes; the next worker in that slot follows it. To
give up a stopped slot's claim, release the review in a comment on the pull
request and delete its record under `reviews/`. Only then does it claim the oldest ready
pull request whose required checks passed, that nobody but its author and bots
has reviewed or commented on, with at most `max_lines` changed lines, no
`skip_paths` path, no commit carrying a `skip_trailers` trailer, and none this
login authored, co-authored or committed. A paged search finds them; partial
data, a changed file present at the head but not text, or a diff and files
longer than a prompt holds, rules one out. The claim
is one comment: the profile's `claim` text, the worker's id and the loop's
marker. A claim read after anyone but the author and bots took part first, or
at once, or on an incomplete read, is deleted by its id (the slot held until it
is gone); one someone deleted is gone. Right before posting, the loop reads
again: the claim standing, the same head, ready, checks passed, not queued. A draft, pending checks or a
queue entry wait; a head it may no longer review (too large, retargeted,
unreadable, its own commit) releases the claim in one comment.

The review agent, Claude Code only, runs with web search and fetch as its only
tools, in an empty directory, without credentials, settings, hooks, skills or
MCP servers, never resumed; only a run that finished, every init event of
which lists exactly those tools and no MCP server, gets anything posted. This
is the CLI's own report, not an OS sandbox: hooks or MCP servers your managed
settings add still load. Its prompt
holds the guide, the pins and the profile's instructions from the base branch,
then the diff, the changed files and the pull request's text and comments as
marked data. The loop posts one review pinned to the head, saying that an agent
wrote it: Approve ending `Verdict: approved`, or Request changes ending
`Verdict: change requested`; a Comment review where the base branch's
CODEOWNERS names this account for a changed file, directly or through a team
(one it cannot read counts). Its marker keeps a text from being posted twice,
and it must pass the publication check. Once this account commits to the pull
request, the loop says so once and stops reviewing it.

## Several workers and stops

`--workers N` runs N worker processes that share one state directory; separate
commands with the same `--state-dir` share it too. Each worker process holds
the lowest free slot `K` while it runs, which names it `<login>-<site>-wK`
(`<site>` a random name the state directory keeps), its worktree and its
claims; a worker that starts later takes over a free slot and releases the
claims its previous holder left without a pull request or pushed branch.
Attempts under way and pushed branches count towards `--max-open-prs`, checked
under a lock against a fresh read. `--agent`
repeated gives the workers different agents, worker K taking the K-th,
cyclically. A worker that crashes is restarted at most five times.

A worker stops when `STOP` exists in the state directory (every worker) or in
`workers/<id>/` (that worker), after its current round; on SIGINT or SIGTERM,
stopping its agent and releasing the claim of an unfinished attempt; once
`--budget` dollars are spent in this run (Claude Code's reported cost; Codex
runs cost `--price` per million tokens, required with `--budget`; a run that
reports no cost counts as `--attempt-budget` when Claude Code enforced that cap,
and otherwise stops every worker of the run for good, no agent starting after
that); after
`--max-hours`; and after 5 failed rounds in a row. With `--max-attempts N` it
authors at most N tasks; with `--loop` it then follows their pull requests and
exits once none needs work (with the queue job, once each merged or closed). A
rate limit pauses authoring and reviewing for 15 minutes. The agent's directory is made again for every
attempt, so a retry finds nothing the cut-short attempt left there, its backend's session record included.

Bare `autoform work`, or `autoform work dashboard [--json]`
(`autoform-work-dashboard/v1`), takes `work run`'s `--checkout`, `--repo`,
`--fork`, `--profile` and `--state-dir`, writes nothing to GitHub, and prints
what each job would do now, each loop pull request with the action it waits
for, then what `work status` prints (JSON: `jobs`, `pull_requests`, `status`).

`autoform work status [--json]` reports spend, attempts, outcomes and pull
request state. It resolves `origin` as `work run` does (a fork clone's source).
Pass `work status` the same `--checkout`, `--repo` or `--state-dir` you gave
`work run`. JSON (`autoform-work-status/v1`) holds `state_dir`, `spent_usd`,
`attempts`, `author_outcomes` (outcome to count), `stop_file` (path or `null`)
and `pull_requests` with `number`, `url`, `task`, `branch`, `agent`, `opened_at`,
and `repairs`, `merges`, `ready_head`, `parked` and `closed` (each `null` until set).

## The state directory

`--state-dir`, by default `$XDG_STATE_HOME/autoform/work/<owner>__<repo>`
(`~/.local/state/...`), holds `ledger.jsonl` (one line per event: claims, agent
runs with their cost, pushes, rounds, stops), `prs/<number>.json`,
`failures.jsonl`, `pending/` (pushed branches without their pull request),
`releases/` (claim releases to retry), `attempts/`, `facts/`, `cache/`,
`reviews/<owner>__<repo>/<login>/<number>.json`, `base/` (the base checkout), and
`workers/<id>/` with the worktree and the agent transcripts.

## Profiles

A profile, `autoform-work-profile/v1` TOML, says what the loop knows about a
project. The first found is used: `--profile FILE`, `.agents/worker/work.toml`
as the base branch's tip has it (never the working tree's), else the defaults.
Every key is optional:

- `[tasks]`: `command`, run from the base checkout, printing the tasks as
  `autoform work list --json` does, or a picker's `{"next": [...], "tasks": ...}`
  of free tasks and `taken_by`; `tasks_option`, how `--tasks FILE_OR_URL`, or
  `source`, the task list read once per evaluation, is passed to it as a file;
  `taken_module`, a Python file of the checkout whose `taken(items, pulls)`
  says which tasks a pull request takes; `phases`; `claims_repo`;
  `claim_issues`, a title prefix: recent open issues with it take the tasks they name.
- `[verify]`: `commands`, run in the worktree; `publish_check`, run on the
  commits and the exact branch, title and body with `{base}`, `{head}` and
  `{metadata}` (a JSON file) filled in, and `publish_check_public`, the option
  that passes each commit already public; `statement_fidelity` (default true);
  `forbidden`, more regular expressions for added Lean lines.
- `[pull_request]`: `branch_prefix`, `claim_branch_prefix`, `body_lines`,
  `blueprint`; `claim = "draft"` for draft claims.
- `[review]`: `bot`, the reviewer's login; `markers`, text its verdicts carry;
  `checks`, the checks its workflow runs. For the review job: `guide`, a file or
  a list, `claim` (the claim comment's text), `skip_paths`, `skip_trailers` and
  `max_lines`.
- `[merge]`: `check` and `handoff`, for the queue job.
- `[agent]`: `instructions`, a text file beside the profile added to every
  prompt.

## What the agent and the checks can reach

Both run inside a sandbox: Linux user and mount namespaces through util-linux's
`unshare` and `setpriv`, else `bwrap` where namespaces cannot be made without
it. Your home, the temporary directories, the
shared memory filesystem, the session's runtime directory and the cgroup tree are replaced by
empty ones, every other mount is read-only, no capability is left, and only
these are bound back: the worktree (writable), the worker's own directory,
Lean's toolchain store and the checkout's Git directory (read-only), and, for
the agent, its own install, the interpreter the loop runs under and this
engine. The checks get no network (their loopback is brought up, since a
project's own checks may serve on it), the agent keeps one, and the rest of the
state directory is hidden from the agent. Where neither mechanism is available
the loop refuses to start, a dry run included, until you pass `--unconfined-checks`
and `--unconfined-agent`, which run them with everything your account reaches;
each is named on standard error, in the start line and in the ledger's
`worker-start` event. macOS has no mechanism the loop trusts, so there it always
refuses: run the loop in a Linux virtual machine or container, or pass both.
It refuses as root too, where a sandbox's root is the machine's own: run it as
an unprivileged account, a user of its own in that container or machine.
The namespace mechanism checks the mounts before a command starts and runs
nothing if one is still writable, apart from kernel filesystems only the
machine's root may write (`configfs`, `efivarfs` and the like).

A run that judges text rather than code — the triage of a task, the repair of a pull request's wording —
works in a directory of its own under the agent's, never in the worktree and never in the loop's own
directory, which its sandbox does not show it.

That is a boundary on the filesystem, not a guarantee: the head's own Lean code
still runs inside the sandbox, the agent still has the network and its own
model key and shares the machine's network stack, a path outside your home that
anyone may read stays readable, and a socket outside the hidden directories (a
container daemon's, a system bus) is still a socket. Where a process table of
its own cannot be had, a command inside can also signal your other processes. Run the loop under an account or in a container holding nothing
else you value. The worker's directories are checked for links all the way up, so a state directory
reached through one (a home that is itself a link, say) is refused: name its real path with `--state-dir`.

The agent's directory is made again before every attempt, a resumed one included, and the checks' before
every verification; a run that works in a directory under the agent's (a review, a triage, the repair of a
pull request's text) is never resumed, and a link found in place of the agent's home or configuration
directory is refused rather than followed. What only the loop writes — transcripts, prompts, the Git configuration the checks
read — lives where no sandbox may write, and so does every file of the repository's settings but the
worktree's own `.git`. Every read and write the loop makes under a path a sandbox could write follows no
link and refuses a parent that is not a real directory; a link found in place of a settings file is
removed rather than written through, and Git puts a worktree's `.git` back itself. What writes into the
worktree, the copy of the Lake packages, runs inside the checks' own sandbox. The loop is a child
subreaper: a process a run leaves behind reparents to it and is killed, in a loop until none is left,
before the loop reads or writes anything that process could reach. One that dodges even that can still
race those reads and writes, which is why each of them follows no link.

Beside the sandbox: every Git call of the loop and of its claim board sets
`core.hooksPath=/dev/null` and `core.fsmonitor=false`, calls in a worker's
worktree name the Git directories recorded when it was made rather than reading
its `.git` file, and the settings a run changed — `config`, `info/*`,
`config.worktree`, the `.git` file, `commondir` — are put back, ending the
round. A pull request the loop opens has maintainer edits off, and a head this
state directory has no record of pushing is parked for a person rather than
built; `--allow-unrecorded-heads` builds it instead, and standard error, the
start line and the ledger say so.
