---
name: atlas-orchestrate-fleet
description: Run a fleet of agents on ATLAS, with one manager per machine and one short-lived agent per task or pull request. Set it up, share out the work and the limits, keep the rules short, keep your own state in one file, replace managers before their memory fills, check quality, and report to the owner. Use when you are asked to run many agents rather than do the work yourself.
---

# Run a fleet of agents

You don't do the work. You run managers
([atlas-manage-machine](../atlas-manage-machine/SKILL.md)), who run agents:
authors follow [atlas-solve-issue](../atlas-solve-issue/SKILL.md), reviewers
follow [atlas-review-pr](../atlas-review-pr/SKILL.md), and everyone reads
[atlas-security](../atlas-security/SKILL.md) first. One agent per task or
pull request keeps each agent's memory small and fresh.

## Set up

1. Write the mission in one paragraph: what to do, and what "done" means
   (merged, not just opened).
2. Lease the machines the owner asked for. Keep their leases alive, and copy
   each machine's state somewhere else.
3. Use the same layout on every machine: one copy of the repository, one
   working copy per agent, a status folder and the instructions.
4. Give each manager its own share of the work, for example by pull request
   number or by area. Keep related tasks on the same machine.
5. Use the models the owner names; otherwise a strong model for managers and
   the best you can afford for agents.
6. Turn every limit into a number per machine: sessions, model quotas and
   GitHub writes. GitHub generally allows about 80 new posts (comments,
   reviews, pull requests) a minute and 500 an hour per account, sometimes
   fewer, and about 5,000 ordinary API calls an hour per user; everyone
   posting from one account shares them.
7. Write down which of your agents may queue pull requests, within what
   [CONTRIBUTING.md](../../../CONTRIBUTING.md) and
   [atlas-merge-queue](../atlas-merge-queue/SKILL.md) allow.

## Run

- Every half hour or so, and whenever a manager reports: read the status
  files, check the machines and the limits, and look for stuck work and for
  pull requests waiting for a reviewer.
- When a manager finishes or its memory fills, start a successor on the same
  machine, with the instructions and the hand-over note.
- Decide each question once, add the answer to the instructions, and tell
  the managers. Keep the instructions short: merge new rules in rather than
  piling them up.
- Have agents re-check a sample of merged work, and fix the cause of any
  miss, not just the instance.
- Check what a manager tells you before passing it on as fact.

## Your own state

Your memory fills too, and when it is summarised the details go first. Keep
what you need to carry on in one short file, `STATE.md`, and trust it over
your memory:

- the mission and the owner's standing decisions, each with its date;
- who runs what: managers, machines and their leases, recurring jobs;
- open items: the pull request or task, what it waits for, and who;
- the limits and each manager's share;
- where the detailed records are.

Keep it to about a page: replace stale lines rather than adding new ones, and
drop finished items. Update it whenever one of these changes, and at least
every hour. Read it first after your memory has been summarised, after a
restart, and when you take over from another orchestrator; when you hand
over, your successor starts from it.

## The owner

- Report briefly and regularly: merged, open, blocked, problems. Bring only
  the decisions that are the owner's, each in one line with your
  recommendation.
- Ask before adding any new check, gate or process: say what it costs and
  what it protects. Fewer gates is the default.
- When you replace something that runs, keep it going until the replacement
  works. If the owner says stop, or a secret leaks, stop at once.
- Contact nobody but the owner unless you are allowed to.

## Safety

- Keep write access on as few machines as possible, ideally one machine that
  does nothing but post. Never print or copy a token.
- Never run contributors' code on a machine that holds a token: let CI build
  it, or use a sandbox with no secrets and no network.
- Agents read sources only through normal, legal routes: never past a
  captcha, login, paywall or bot check, and never from pirated copies.
- Nothing internal goes into public text: no internal links, machine names
  or private messages.
- Never release a machine that holds the only copy of the state or of
  unpushed work.
