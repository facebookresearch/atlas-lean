"""Unattended contribution loop: ``autoform work run [--loop]``.

A worker repeats rounds. Each round does one job, the first that applies:
fix one of the loop's own open pull requests (answer a person, merge the base
branch into a conflicting branch, address the review bot's requested changes,
repair a failed check), check a merge-ready one with the project's read-only
merge check and hand it off, review someone else's, or author a new ready task;
the profile opts in to queueing and reviewing. An author attempt claims the
task on the claim board (and, if the profile asks, with a draft pull request),
runs a coding agent without GitHub credentials, verifies the result itself, and
only then pushes the change and opens or readies its pull request, which is the
task's public claim. The loop never merges, queues or dequeues, and touches pull
requests it did not open only to review them.

The modules: :mod:`.profile` (what the loop knows about a project),
:mod:`.state` (the shared state directory), :mod:`.gitops` and
:mod:`.github` (the only writers to remotes), :mod:`.tasks` (task lists and
picking), :mod:`.agents` (Claude Code and Codex), :mod:`.verify` (the
harness's own checks), :mod:`.prstate` (reading a pull request's state),
:mod:`.review` (the review job's decisions), :mod:`.worker` (rounds) and
:mod:`.cli` (the command line and the supervisor of several workers). ``autoform_cli/reference/work-loop.md`` is the user contract.
"""

from __future__ import annotations
