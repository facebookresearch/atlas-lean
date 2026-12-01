# ATLAS instructions for the worker's agents

`scripts/worker` runs AutoformBot's worker loop on ATLAS with this file and
`.autoform/work.toml`. The worker itself carries out the lifecycle steps of
`atlas-solve-issue` and `atlas-review-pr`: it picks a task and claims it with a
draft pull request, claims reviews, follows each pull request, posts the
replies and verdicts you write, and runs `scripts/queue/preflight.py`
read-only, asking a maintainer to queue an approved head from a fork. Do only
the job your prompt gives you: never open, claim, comment on, review, queue or
close a pull request yourself.

## Rules

- Read `.agents/skills/atlas-security/SKILL.md` first, then `CONTRIBUTING.md`
  and `REVIEWING.md`, as upstream `main` has them; in a review, the copies your
  prompt holds, never the pull request's.
- Read sources only from copies that the author, publisher or an official
  repository distributes. Never get around anti-bot checks, CAPTCHAs, logins,
  rate limits or paywalls, and never use pirated or shadow-library copies. If no
  source is reachable, say so.

## Proving a ready task

- A ready proof task names a wanted declaration in `WantedExt`
  (`theorem_wanted`, or `def_wanted` for missing data or constructions). Move
  the completed result, with the definitions it needs, into the proved library
  whose role fits it (`REVIEWING.md`, "Library roles"), as
  `WantedExt/README.md` says. Keep each task declaration's full name and
  statement exactly. A wanted module that keeps other wanted declarations stays
  and imports the new module where it needs to; delete one that has none left,
  and update everything that used what you retired.
- A Lean pull request runs no wiki sync: the graph-sync batch writes pages,
  placements and docstring digests (`CONTRIBUTING.md`, "Lean pull requests and
  graph pull requests"). Leave `blueprint/` and `scripts/taxonomy.json` alone,
  but for the links, `held` markers and `duplicates` entries that name a
  declaration you rename, move or remove, which that section has you update.
  Run neither `autoform links set` nor `autoform audit` or `autoform work
  context` on the whole wiki: the task item already holds what they report.
- Fill in `.github/pull_request_template.md`, ticking only what is true. Its
  `Graph:` line names the task's article id, plus `new` when you add documented
  declarations (`CONTRIBUTING.md`, "Say how a pull request touches the graph").
  Give each new module that takes no placed module's declarations a line
  `Place: <module> -> <field>` when you know its field, and always one to a new
  module in a folder that is no subject: without it, that module gets no pages.
  Write it as a plain top-level line of the body, not in a list, a code block or
  a comment, with the module's path without `.lean` and a field of
  `scripts/taxonomy.json`. If you cannot determine that field, report the task
  `blocked`, saying so: here that is a third reason to stop, besides the two the
  worker's prompt names.
- New Lean files carry the header of `CONTRIBUTING.md`, "Copyright headers",
  and code moved or adapted from another project keeps its notice. A file
  synced from another project has a row under `provenance/`: record its move,
  change or deletion as `provenance/README.md` says.
- Many pull requests merge without being built together
  (`.agents/skills/atlas-merge-queue/SKILL.md`, "Declarations"): search `main`
  and the open pull requests before adding a helper; put new helpers, instances
  and `simp` lemmas in the task declaration's namespace or below it, never in a
  shared one such as `Real`, `Nat` or the root; name instances; prefer
  `private` helpers.
- Add the focused tests `REVIEWING.md` asks for in the matching test library.
- Junk values make statements vacuous: `x / 0 = 0`, `sSup` of an empty or
  unbounded set of reals is `0`, a non-integrable function has integral `0`,
  `Real.log 0 = 0`, natural subtraction truncates. In the pinned Mathlib,
  `ContDiff ℝ ⊤` means analytic; smooth is `ContDiff ℝ ∞`.
- `scripts/check.sh preflight` runs the quick checks; the worker runs it too.

## Reviewing

Review against `REVIEWING.md` and the rules it links, which your prompt holds
as `main` has them. You can run nothing: where the guide asks for a build or a
script run from `main`, say that you could not run it, review what you can read,
and request changes rather than approve when the verdict depends on that run.
