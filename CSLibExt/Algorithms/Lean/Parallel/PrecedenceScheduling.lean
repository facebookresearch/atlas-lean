/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.ProjectNetwork.JobSplitting
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Preorder.Chain

/-!
# Precedence-constrained list scheduling

A finite set of jobs with positive integer durations and acyclic finish-to-start constraints
runs on a positive number of identical machines. Jobs run without interruption, in half-open
intervals of natural-number slots. A schedule records start times, not machine identities, and
imposes the machine limit on the number of simultaneous jobs. It is greedy when a job whose
predecessors have finished can wait past the current slot only if every machine is busy.
The span is the maximum sum of durations of a chain in the strict precedence order; it is zero
for an empty job set. This specifies schedules, not a priority-list algorithm or a makespan bound.

## References

* R. L. Graham, *Bounds for Certain Multiprocessing Anomalies*, Bell System Technical Journal
  45(9) (1966), §1.1, pp. 1563–1564: the rule for starting available jobs.
* R. L. Graham, *Bounds on Multiprocessing Timing Anomalies*, SIAM Journal on Applied
  Mathematics 17(2) (1969), §2, p. 416 (the model and half-open intervals), and §3,
  pp. 419–420 (chains of tasks and their total processing time).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Parallel

/-- **Load of a slot.** With durations `p` and start times `s` on a finite job type, slot `t`
contains exactly the jobs `j` satisfying `s j ≤ t < s j + p j`. The load is their number;
a job counts in its start slot but not at its finish, and zero-duration jobs do not count. -/
def slotLoad {J : Type*} [Fintype J] (p s : J → ℕ) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun j => s j ≤ t ∧ t < s j + p j).card

/-- **Schedule with precedence constraints.** A schedule of finitely many jobs of positive
natural-number durations `p` on `m > 0` identical machines, with an acyclic precedence digraph
`G`, assigns a natural-number start time to every job. An edge `i → j` requires
`start i + p i ≤ start j`, so a successor may start exactly when its predecessor finishes.
Jobs run without interruption in `[start j, start j + p j)`, with at most `m` jobs running in
any slot. No machine labels are fixed; the job set may be empty. -/
structure PrecedenceSchedule {J : Type*} [Fintype J] (G : Digraph J) (p : J → ℕ) (m : ℕ) where
  /-- The first slot in which each job runs. -/
  start : J → ℕ
  /-- Each job occupies at least one slot. -/
  duration_pos : ∀ j, 0 < p j
  /-- At least one machine is available. -/
  machines_pos : 0 < m
  /-- The precedence constraints contain no directed cycle. -/
  acyclic : G.IsAcyclic
  /-- Each job starts no earlier than the finish of each predecessor. -/
  precedence : Cslib.Scheduling.ProjectNetwork.IsPrecedenceFeasible G p start
  /-- No slot uses more than the available machines. -/
  capacity : ∀ t, slotLoad p start t ≤ m

/-- **Greedy schedules with precedence constraints.** For a `PrecedenceSchedule` `S` of finite
jobs of positive integer duration, acyclic precedence `G`, and `m > 0` identical machines,
`S.Greedy` means that for every slot `t` and job `j` with `t < S.start j`, if every predecessor
`i` of `j` finishes by `t` (`S.start i + p i ≤ t`), then exactly `m` jobs run in slot `t`.
A job starting at `t` already counts in that slot's load, so is not a waiting job. A free machine
is allowed when no ready job waits, including after the last finish or when there are no jobs.
This is the no-avoidable-idleness condition of Graham's list schedules, without specifying a
priority list or tie-breaking rule (Graham, 1966, §1.1, pp. 1563–1564; 1969, §2, p. 416). -/
def PrecedenceSchedule.Greedy {J : Type*} [Fintype J] {G : Digraph J} {p : J → ℕ} {m : ℕ}
    (S : PrecedenceSchedule G p m) : Prop :=
  ∀ t j, t < S.start j → (∀ i, G.Adj i j → S.start i + p i ≤ t) → slotLoad p S.start t = m

/-- **Span of a precedence digraph.** The maximum total duration `∑ j ∈ c, p j` over subsets
`c` of the finite job type whose distinct jobs are pairwise comparable by nonempty directed
reachability in `G`. For acyclic `G`, this is a chain in the strict precedence order, even if
`G` lists only immediate constraints. The empty chain has duration zero, so the span is zero
when the job type is empty. The formula also allows zero durations and does not depend on a
schedule or on the number of machines. See Graham (1969), §3, pp. 419–420, for chain durations. -/
noncomputable def PrecedenceSchedule.span {J : Type*} [Fintype J] (G : Digraph J)
    (p : J → ℕ) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter fun c : Finset J =>
    IsChain (Relation.TransGen G.Adj) (c : Set J)).sup fun c => ∑ j ∈ c, p j

end Cslib.Algorithms.Lean.Parallel
