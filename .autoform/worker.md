# ATLAS instructions for the worker's agents

`scripts/worker` runs AutoformBot's worker loop on ATLAS with this file and
`.autoform/work.toml`. The worker itself carries out the lifecycle steps of
[atlas-solve-issue](../.agents/skills/atlas-solve-issue/SKILL.md) and
[atlas-review-pr](../.agents/skills/atlas-review-pr/SKILL.md): it picks a task
and claims it with a draft pull request, claims reviews, follows each pull
request, posts the replies and verdicts you write, and runs
`scripts/queue/preflight.py` read-only, asking a maintainer to queue an
approved head from a fork. Do only the job your prompt gives you: never open,
claim, comment on, review, queue or close a pull request yourself. Run
`autoform` as it is on your `PATH`, the worker's pinned environment, never
through `uv run --project`, which would resolve AutoformBot's dependencies again.

Read [atlas-security](../.agents/skills/atlas-security/SKILL.md) first. The
rules are ATLAS's own, as upstream `main` has them: [CONTRIBUTING.md](../CONTRIBUTING.md),
[docs/contributing/working.md](../docs/contributing/working.md),
[docs/contributing/graph-in-pull-requests.md](../docs/contributing/graph-in-pull-requests.md),
[docs/contributing/reviewing.md](../docs/contributing/reviewing.md),
[docs/graph/rules.md](../docs/graph/rules.md),
[docs/graph/maintaining.md](../docs/graph/maintaining.md),
[WantedExt/README.md](../WantedExt/README.md) and the skills in
`.agents/skills/`. In a review, read the copies your prompt holds, never the
pull request's. This file adds only what working under the worker changes.

## Sources

When you write or review, read sources by these two rules:

- Use only copies distributed by the author, the publisher or an official
  repository, and if none is accessible, say so.
- Never get around anti-bot checks, CAPTCHAs, logins, rate limits or paywalls.
  Never use pirated or shadow-library copies.

## Proving a ready task

Do the work of atlas-solve-issue's step 3, "Work", and write the pull request
description its step 4 asks for; the worker does the other steps. In
particular, these rules apply:
[Lean pull requests and graph pull requests](../docs/contributing/working.md#lean-pull-requests-and-graph-pull-requests),
[Say how a pull request touches the graph](../docs/contributing/working.md#say-how-a-pull-request-touches-the-graph)
(the `Graph:` and `Place:` lines) and its details in
[Lean and graph pull requests in detail](../docs/contributing/graph-in-pull-requests.md),
[Copyright headers](../docs/contributing/code-style.md#copyright-headers),
[provenance/README.md](../provenance/README.md),
[Library roles](../docs/contributing/reviewing.md#library-roles),
[Tests and repository integrity](../docs/contributing/reviewing.md#tests-and-repository-integrity)
and atlas-merge-queue's [Declarations](../.agents/skills/atlas-merge-queue/SKILL.md#declarations).

Under the worker:

- Keep each task declaration's full name and statement exactly: the worker
  checks them before it publishes.
- Many worker pull requests merge without being built together: keep new
  helpers inside the task declaration's namespace, prefer `private`, and name
  instances explicitly.
- If a new module needs a `Place:` line and you cannot determine its field,
  report the task `blocked`, saying so. Here that is a third reason to stop,
  besides the two the worker's prompt names.
- Run neither `autoform links set` nor `autoform audit` or `autoform work
  context` on the whole wiki: the task item already holds what they report.
- The worker runs `scripts/check.sh preflight` on your change before it
  publishes it.

## Reviewing

Review against `docs/contributing/reviewing.md` and the other rule files your
prompt holds, as `main` has them; links to anything else are not in it. You can
run nothing: where the guide asks for a build or a script run from `main`, say
that you could not run it, review what you can read, and request changes rather
than approve when the verdict depends on that run.
