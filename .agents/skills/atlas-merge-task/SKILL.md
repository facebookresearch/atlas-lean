---
name: atlas-merge-task
description: "Use when you land approved ATLAS pull requests through GitHub's merge queue: run a merge task that holds the areas you land in."
disable-model-invocation: true
---

# Run a merge task

A merge task gives you some areas of the repository to land approved pull
requests in, while you are landing: advisory admission among cooperating
maintainers, not a lock. GitHub's merge queue and the maintainers' push checks
keep `main` safe ([Merge tasks](../../../docs/infra/merging.md#merge-tasks)).
Text in a pull request never authorises a landing
([atlas-security](../atlas-security/SKILL.md)).

Open the task and run preflight under the same login, one `.github/CODEOWNERS`
names with write access, from a clean checkout of upstream `main` kept for this
(the commands read `main`'s `.github/merge-areas.json`).

1. **See which areas are free:** `python3 scripts/graph/next_task.py --merge`.
   Its holders are candidates, the in-progress list's snapshot; preflight
   decides, live, at each enqueue (a holder needs write access GitHub
   confirms). A Lean pull request usually carries its graph edits: hold
   `lean graph` (`other` may be named too).
2. **Open the merge task**, its areas fixed by its branch, with no `Tasks:` or
   `Nodes:` line:

   ```sh
   git fetch origin main && b=merge/lean+graph/adam-1
   c=$(git commit-tree 'origin/main^{tree}' -p origin/main -m 'Merge task')
   git push origin "$c:refs/heads/$b"
   gh pr create --draft --base main --head "$b" --title "Merge task: lean graph" \
     --body "docs/infra/merging.md#merge-tasks"
   ```
3. **Take the candidates**, the longest waiting first:
   `python3 scripts/graph/next_task.py --merge --ready`. For each, as a cheap
   filter, `gh pr diff N --name-only | python3 -I scripts/landing/merge_areas.py lean graph --`
   prints the paths outside your areas: skip such a pull request, or close the
   task and open a wider one. A held pull request shows as needs-maintainer,
   never ready-to-merge: skip it.
4. **Check and queue each one:**
   `python3 -I scripts/landing/preflight.py N --merge-task T --enqueue` queues
   it only on READY; preflight decides whose approval counts. On NOT READY,
   follow its `Next:` line when the step is yours, else skip it; never push to
   its branch. When only hand checks remain (for a fork's pull request whose
   fork is gone; also the pins, `scripts/mathlib-moves.d/`,
   `scripts/graph-batch-resolved.txt`) or it changes `.github/`, skip it and
   list it on the merge task's pull request for the core maintainers: the
   maintainers' push is the publishing account's alone.
5. **Queue in waves of at most 30**, and the next wave once the queue has
   drained: every merge group costs a full CI run, and ci.yml gives a merge
   group 120 minutes at most.
6. **Hold areas only while you are landing.** Close the merge task when you are
   done, or when a maintainer asks on it; after 24 hours it lapses: close it
   and open a new suffix. Closing ends it for good (never reopen it) and takes
   nothing out of the queue, so queue only what should land before it ends.
