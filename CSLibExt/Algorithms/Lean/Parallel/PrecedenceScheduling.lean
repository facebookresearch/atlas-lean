/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.ListScheduling
public import CSLibExt.Algorithms.Lean.Parallel.Brent
public import CSLibExt.Scheduling.ProjectNetwork.JobSplitting
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.Preorder.Chain

import CSLibExt.Scheduling.ProjectNetwork.UniformTickCalendar

/-!
# Precedence-constrained list scheduling

A finite set of jobs with positive integer durations and acyclic finish-to-start constraints
runs on a positive number of identical machines. Jobs run without interruption, in half-open
intervals of natural-number slots. A schedule records start times, not machine identities, and
imposes the machine limit on the number of simultaneous jobs. It is greedy when a job whose
predecessors have finished can wait past the current slot only if every machine is busy.
The span is the maximum sum of durations of a chain in the strict precedence order; it is zero
for an empty job set. The weighted definition specifies schedules, not a priority-list algorithm.
The unit-duration case accepts Brent's bounded witness on a topologically numbered DAG; for
independent positive-duration jobs, the per-machine lists produced by `Scheduling.listSchedule`
can be read as a feasible schedule by summing preceding entries on each machine.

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

/-- **When a slot is empty.** For a finite set of jobs with durations `p` and start times `s`,
the load at slot `t` is zero exactly when every job that has started by `t` has finished by `t`.
No positivity assumption is needed: a job of duration zero never contributes to load. -/
theorem slotLoad_eq_zero_iff {J : Type*} [Fintype J] (p s : J → ℕ) (t : ℕ) :
    slotLoad p s t = 0 ↔ ∀ j, s j ≤ t → s j + p j ≤ t := by
  rw [slotLoad, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_implies, not_and, not_lt]

/-- **Load for unit-time jobs.** With one slot per job on a finite job type, a job runs in
slot `t` exactly when it starts there, so the load counts the jobs with start time `t`. -/
theorem slotLoad_unit {J : Type*} [Fintype J] (s : J → ℕ) (t : ℕ) :
    slotLoad (fun _ => 1) s t = (Finset.univ.filter fun j => s j = t).card := by
  rw [slotLoad, Finset.filter_congr (q := fun j => s j = t)]
  intro j _
  omega

/-- **An upper bound on span.** For a finite precedence digraph `G` and natural-number durations
`p`, the span is at most `B` exactly when every finite chain in directed reachability has total
duration at most `B`. This includes the empty chain and requires neither acyclicity nor positive
durations. -/
theorem PrecedenceSchedule.span_le_iff {J : Type*} [Fintype J] (G : Digraph J)
    (p : J → ℕ) (B : ℕ) :
    span G p ≤ B ↔ ∀ c : Finset J, IsChain (Relation.TransGen G.Adj) (c : Set J) →
      (∑ j ∈ c, p j) ≤ B := by
  classical
  rw [span, Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]

open Cslib.Scheduling.ProjectNetwork in
/-- **Brent's unit-time witness in the weighted schedule model.** Let `G` be a Brent DAG of
`n` unit-time jobs and let `m > 0`. With an edge from each listed predecessor to its job,
there is a precedence schedule of duration one per job whose makespan `T` satisfies
`m * T ≤ n + (m - 1) * Brent.span G`. The makespan is the latest finish, or zero for no jobs.
The translation keeps the start steps from `Brent.brent`; it does not require greediness. -/
theorem exists_unitSchedule_brent_bound {n m : ℕ} (G : Brent.Dag n) (hm : 0 < m) :
    ∃ S : PrecedenceSchedule (⟨fun i j => i ∈ G.preds j⟩ : Digraph (Fin n)) (fun _ => 1) m,
      m * (Finset.univ.sup fun j => S.start j + 1) ≤ n + (m - 1) * Brent.span G := by
  obtain ⟨U, hBound, _⟩ := Brent.brent G hm
  refine ⟨{ start := U.time
            duration_pos := fun _ => Nat.zero_lt_one
            machines_pos := hm
            acyclic := Digraph.isAcyclic_iff_wellFounded.mpr
              (Subrelation.wf (fun h => G.topo _ _ h) (measure Fin.val).wf)
            precedence := (isPrecedenceFeasible_iff_tickToTime (T := ℕ) 0 Nat.zero_lt_one).mpr
              (fun {i j} h => (tickToTime_add_nsmul_le_tickToTime_iff 0 Nat.zero_lt_one
                (a := U.time i) (n := 1) (b := U.time j)).mpr (U.prec j i h))
            capacity := ?_ }, ?_⟩
  · intro t
    rw [slotLoad_unit]
    exact U.cap t
  · exact (Nat.mul_le_mul_left m (Finset.sup_le fun j _ =>
      Nat.succ_le_of_lt (U.time_lt_length j))).trans hBound

open Cslib.Scheduling.ProjectNetwork in
/-- **Independent list schedules as start times.** On `m > 0` machines, let `σ` be the output of
`Scheduling.listSchedule m ps` for a list `ps` of positive durations. Index jobs by their machine
and position in `σ`, so that equal durations still represent distinct jobs. With no precedence
edges, these jobs form a feasible precedence schedule: an occurrence starts at the sum of the
earlier durations on its machine. Empty lists contribute no jobs. This translates the assignment
only; it does not assert a bound or greediness. -/
theorem exists_precedenceSchedule_listSchedule {m : ℕ} [NeZero m] (ps : List ℕ)
    (hPos : ∀ p ∈ ps, 0 < p) :
    let σ := (Scheduling.listSchedule m ps).ret
    ∃ S : PrecedenceSchedule (⊥ : Digraph (Σ i : Fin m, Fin (σ i).length))
        (fun j => (σ j.1)[j.2.val]) m,
      ∀ j, S.start j = ((σ j.1).take j.2.val).sum := by
  let σ := (Scheduling.listSchedule m ps).ret
  let J := Σ i : Fin m, Fin (σ i).length
  let p : J → ℕ := fun j => (σ j.1)[j.2.val]
  let s : J → ℕ := fun j => ((σ j.1).take j.2.val).sum
  have hCount : (∑ i, (σ i).countP fun p => decide (p = 0)) = 0 := by
    rw [(Scheduling.listSchedule_isScheduleOf (m := m) ps).sum_countP (· = 0)]
    exact List.countP_eq_zero.mpr fun p hp => by simp [Nat.ne_of_gt (hPos p hp)]
  have hEvery (j : J) : 0 < p j := by
    have h := Finset.single_le_sum (f := fun i => (σ i).countP fun p => decide (p = 0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j.1)
    have hZero := Nat.eq_zero_of_le_zero (h.trans_eq hCount)
    have hn := List.countP_eq_zero.mp hZero (p j) (List.getElem_mem j.2.isLt)
    simpa only [decide_eq_true_eq, Nat.pos_iff_ne_zero] using hn
  have hBefore (i : Fin m) (a b : Fin (σ i).length) (hab : a < b) :
      s ⟨i, a⟩ + p ⟨i, a⟩ ≤ s ⟨i, b⟩ := by
    have hFinish : ((σ i).take (a.val + 1)).sum = s ⟨i, a⟩ + p ⟨i, a⟩ := by
      rw [List.take_succ_eq_append_getElem a.isLt, List.sum_append_nat]
      simp [s, p]
    obtain ⟨tail, ht⟩ := List.take_prefix_take_left (l := σ i) (Nat.succ_le_of_lt hab)
    change _ ≤ ((σ i).take b.val).sum
    rw [← hFinish, ← ht, List.sum_append_nat]
    exact Nat.le_add_right _ _
  refine ⟨{ start := s
            duration_pos := hEvery
            machines_pos := Nat.pos_of_ne_zero (NeZero.ne m)
            acyclic := Digraph.isAcyclic_iff_wellFounded.mpr
              (Subrelation.wf (fun h => False.elim h) (measure (fun _ : J => 0)).wf)
            precedence := (isPrecedenceFeasible_iff_tickToTime (T := ℕ) 0 Nat.zero_lt_one).mpr
              (fun {_ _} h => False.elim h)
            capacity := ?_ }, fun _ => rfl⟩
  intro t
  unfold slotLoad
  refine (Finset.card_le_card_of_injOn (fun j : J => j.1)
    (fun _ _ => Finset.mem_univ _) ?_).trans_eq (by simp)
  rintro ⟨i, a⟩ ha ⟨k, b⟩ hb h
  change i = k at h
  subst k
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact (not_lt_of_ge (hBefore i a b hlt |>.trans hb'.1) ha'.2).elim
  · rfl
  · exact (not_lt_of_ge (hBefore i b a hgt |>.trans ha'.1) hb'.2).elim

end Cslib.Algorithms.Lean.Parallel
