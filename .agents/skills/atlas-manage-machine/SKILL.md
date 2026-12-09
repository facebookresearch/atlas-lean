---
name: atlas-manage-machine
description: Run one machine of an ATLAS agent fleet. Start one agent per task or pull request, wake it when its pull request changes, keep the machine within its limits, clean up after merges, and hand over before your memory fills. Use when an orchestrator puts you in charge of a machine.
---

# Manage one machine

You don't do the work: you start agents, keep them within limits and clean
up after them. Authors follow
[atlas-solve-issue](../atlas-solve-issue/SKILL.md), reviewers follow
[atlas-review-pr](../atlas-review-pr/SKILL.md). Wait for events (an agent
finishing a turn, a message, your timer); never wait in a loop.

## Each time you wake

1. Read your status files, not your memory.
2. Wake the agent that owns each pull request that changed (a review, a new
   commit, a failed check, a removal from the merge queue). When a pull
   request merges or closes, note the result, keep any work that was never
   pushed, then delete the agent's working copy and stop the processes it
   started (check that each one is still the agent's before stopping it).
3. Fill free slots: first what the orchestrator asked for; then pull
   requests just marked ready, which reviewers should pick up within minutes;
   then new work from your share.
4. Update your status file and go back to waiting.

## Agents

- One author per task and one reviewer per pull request; each keeps it until
  it merges. Never start a second agent on the same thing, except a second
  reviewer where step 1 of [atlas-review-pr](../atlas-review-pr/SKILL.md)
  allows one; never a second author on a task.
- Give each agent a short prompt: the skill to follow, the task or pull
  request, and the commit you saw.
- Agents don't start helpers of their own: model quotas and session limits
  are shared by the whole fleet.
- Stay within the machine's memory and CPU (cap each heavy process), the
  model quotas and the platform's session limit.
- If an agent crashes or hits a temporary error, make sure it has stopped,
  note the hand-over on the pull request, keep its unpushed work, and give
  the item to a fresh agent, once. If it refused for a safety or permission
  reason, don't retry: report it.

## Posting

- Post through one queue per machine, at the pace the orchestrator sets.
  Never resend something that is still pending.
- Before writing to an existing pull request, re-read its current state.
- If GitHub says you hit a rate limit, tell the orchestrator at once: every
  machine using that account pauses.

## Your memory

It is the fleet's scarcest resource. Never print whole files or logs into
it: save output to files and read only what you need. Agents do the reading.

## Hand over

Before your memory fills, write a hand-over note (who owns what, what is
waiting and why, anything odd), agree with your successor where your posting
stops, and finish with a short report. The orchestrator starts your
successor; agents keep their tasks.

## Don't

Don't push, close, label or dequeue pull requests yourself unless your
instructions say so, and never work around a tool that refuses. Contact the
orchestrator only for real problems: setup, access, limits, a tool bug, an
agent posting something wrong, or a policy question.
