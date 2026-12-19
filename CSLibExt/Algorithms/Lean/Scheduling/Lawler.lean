/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TopologicalSort
public import CSLibExt.Scheduling.SingleMachine.Lateness
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.WithBotTop
import Mathlib.Data.List.Induction
import Mathlib.Tactic

/-!
# Lawler's backward rule for one machine

All jobs are available at time zero and each has a nonnegative integer processing time.
An arc requires its source to precede its target. Each job has its own nondecreasing
completion cost, and the objective is the maximum, not the sum. Choose a sink of the
remaining jobs whose cost is smallest **at their total processing time**, then place it
last. Bibliographic reference: E. L. Lawler (1973), *Optimal Sequencing of a Single Machine
Subject to Precedence Constraints*. The exchange and executable correctness are proved here.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Lawler

open Cslib.Scheduling.SingleMachine

variable {J K : Type*} [DecidableEq J] [LinearOrder K]

/-- **Peak completion cost of a single-machine sequence.** Starting at `t`, job `j`
finishes at `t + p j`; the remaining sequence begins there. The empty maximum is bottom.
For signed costs without a bottom element, lift them into `WithBot`.

Source: E. L. Lawler (1973), *Optimal Sequencing of a Single Machine Subject to Precedence
Constraints*, for the maximum-completion-cost objective. -/
def peak [OrderBot K] (p : J → ℕ) (f : J → ℕ → K) : ℕ → List J → K
  | _, [] => ⊥
  | t, j :: l => max (f j (t + p j)) (peak p f (t + p j) l)

/-- **Peak cost is bounded exactly when every job's completion cost is bounded.**
For a list without repetitions, the recursive fold agrees with the existing single-machine
`completionTime` of each listed job, shifted by the initial time. Missing jobs do not
enter this fold, and a full schedule contains every job.

Source: Lawler (1973), *Optimal Sequencing of a Single Machine Subject to Precedence
Constraints*. The connection to the single-machine completion-time API is proved here. -/
theorem peak_le_iff_completionTime [OrderBot K] (p : J → ℕ) (f : J → ℕ → K)
    {l : List J} (nd : l.Nodup) (s : ℕ) (B : K) : peak p f s l ≤ B ↔
    ∀ j ∈ l, f j (s + completionTime p l j) ≤ B := by
  induction l generalizing s with
  | nil => simp [peak]
  | cons j l ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    rw [peak, max_le_iff, ih nodup, List.forall_mem_cons, completionTime_cons_self]
    apply and_congr_right; intro _
    apply forall_congr'; intro i
    apply forall_congr'; intro hi
    have ne : i ≠ j := fun eq => fresh (eq ▸ hi)
    rw [completionTime_cons_of_ne p l ne, Nat.add_assoc]

omit [DecidableEq J] in
private theorem peak_mono [OrderBot K] {p q : J → ℕ} {f : J → ℕ → K}
    (mono : ∀ j, Monotone (f j)) (dur : ∀ j, p j ≤ q j) (l : List J) {s t : ℕ} (st : s ≤ t) :
    peak p f s l ≤ peak q f t l := by
  induction l generalizing s t with
  | nil => rfl
  | cons j l ih =>
    have le := Nat.add_le_add st (dur j)
    exact max_le_max (mono j le) (ih le)

omit [DecidableEq J] in
private lemma peak_append [OrderBot K] (p : J → ℕ) (f : J → ℕ → K) (s : ℕ) (u v : List J) :
    peak p f s (u ++ v) = max (peak p f s u) (peak p f (s + (u.map p).sum) v) := by
  induction u generalizing s with
  | nil => simp [peak]
  | cons j u ih => simp [peak, ih, max_assoc, Nat.add_assoc]

private lemma peak_erase [OrderBot K] {p : J → ℕ} {f : J → ℕ → K}
    (mono : ∀ j, Monotone (f j)) (x : J) (l : List J) (s : ℕ) :
    peak p f s (l.erase x) ≤ peak p f s l := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    by_cases eq : i = x
    · subst i; rw [List.erase_cons_head]; apply le_trans _ (le_max_right ..)
      exact peak_mono mono (fun _ => le_rfl) l (Nat.le_add_right ..)
    · rw [List.erase_cons_tail (by simpa using eq)]
      exact max_le_max le_rfl (ih _)

/-- **No successor among the remaining jobs.** This tests only outgoing precedence arcs:
`Sink g l x` can hold even if `x` is not in `l`. To be eligible for the final slot, `x`
must also be in `l`. An arc to a job already fixed in the suffix is harmless.

Source: Lawler (1973), *Optimal Sequencing of a Single Machine Subject to Precedence
Constraints*, for backward scheduling by eligible last jobs. -/
def Sink (g : DirectedAdjacency J) (l : List J) (x : J) : Prop := ∀ y ∈ l, ¬g.Edge x y

/-- **Remaining jobs eligible for the final slot.** Filter the current list by absence
of outgoing arcs into that list; no transitive closure is needed.

Source: Lawler (1973), *Optimal Sequencing of a Single Machine Subject to Precedence
Constraints*. The executable eligibility check is verified here. -/
def sinks (g : DirectedAdjacency J) (l : List J) : List J :=
  l.filter fun x => !(l.any (fun y => g.hasEdge x y))

private lemma mem_sinks {g : DirectedAdjacency J} {l : List J} {x : J} :
    x ∈ sinks g l ↔ x ∈ l ∧ Sink g l x := by
  simp [sinks, Sink, List.any_eq_true, ← Bool.not_eq_true,
    DirectedAdjacency.hasEdge_eq_true]

/-- **Lawler's backward-choice certificate.** The empty list needs no choices. Otherwise
choose a remaining sink `x` minimizing its cost at the total remaining duration, solve
the list with `x` removed, and append `x`. Any minimizing tie is permitted.

Source: E. L. Lawler (1973), *Optimal Sequencing of a Single Machine Subject to Precedence
Constraints*. The recursive certificate is verified here. -/
inductive Choices (g : DirectedAdjacency J) (p : J → ℕ) (f : J → ℕ → K) :
    List J → List J → Prop where
  | nil : Choices g p f [] []
  | snoc {l q : List J} {x : J} (mem : x ∈ l) (last : Sink g l x)
      (best : ∀ y ∈ l, Sink g l y → f x (l.map p).sum ≤ f y (l.map p).sum)
      (prefixChoice : Choices g p f (l.erase x) q) : Choices g p f l (q ++ [x])

/-- **Executable backward scheduler.** Process the input graph's complete job enumeration.
At every stage scan the remaining sinks and minimize the job-dependent cost at that
stage's horizon. A missing sink returns `none`, not a partial schedule.

Source: Lawler (1973), *Optimal Sequencing of a Single Machine Subject to Precedence
Constraints*. The list implementation uses the existing `DirectedAdjacency` interface. -/
def schedule (g : DirectedAdjacency J) (p : J → ℕ) (f : J → ℕ → K) : Option (List J) :=
  go g.vertices.length g.vertices
where
  /-- Run the backward sink scan with a bound on the remaining number of selections. -/
  go : ℕ → List J → Option (List J)
    | _, [] => some []
    | 0, _ :: _ => none
    | fuel + 1, j :: l => do
      let x ← (sinks g (j :: l)).minOn? (fun k => f k (((j :: l).map p).sum))
      let q ← go fuel ((j :: l).erase x)
      return q ++ [x]

private theorem sound_run {g : DirectedAdjacency J} {p : J → ℕ} {f : J → ℕ → K}
    (fuel : ℕ) (l q : List J) (h : schedule.go g p f fuel l = some q) : Choices g p f l q := by
  induction fuel generalizing l q with
  | zero => cases l with
    | nil => simp only [schedule.go, Option.some.injEq] at h; subst q; exact .nil
    | cons => simp [schedule.go] at h
  | succ fuel ih => cases l with
    | nil => simp only [schedule.go, Option.some.injEq] at h; subst q; exact .nil
    | cons j l =>
      let rem := j :: l
      cases pick : (sinks g rem).minOn? (fun k => f k (rem.map p).sum) with
      | none => simp [schedule.go, ← show rem = j :: l from rfl,pick] at h
      | some x =>
        cases step : schedule.go g p f fuel (rem.erase x) with
        | none => simp [schedule.go, ← show rem = j :: l from rfl,pick,step] at h
        | some u =>
          have eq : u ++ [x] = q := by
            simpa [schedule.go, ← show rem = j :: l from rfl,pick,step] using h
          subst q
          have member := mem_sinks.mp (List.minOn?_mem pick)
          apply Choices.snoc member.1 member.2 _ (ih _ _ step)
          intro y hy ey; rw [← List.minOn_eq_of_minOn?_eq_some pick]
          exact List.apply_minOn_le_of_mem (f := fun k => f k (rem.map p).sum)
            (mem_sinks.mpr ⟨hy, ey⟩)

private lemma run_exists_of_rank (g : DirectedAdjacency J) (p : J → ℕ) (f : J → ℕ → K)
    (rank : J → ℕ) (forward : ∀ i j, g.Edge i j → rank i < rank j) (fuel : ℕ) (l : List J)
    (enough : l.length ≤ fuel) : ∃ q, schedule.go g p f fuel l = some q := by
  induction fuel generalizing l with
  | zero => obtain rfl : l = [] := List.length_eq_zero_iff.mp (by omega); exact ⟨[],rfl⟩
  | succ fuel ih =>
    cases l with
    | nil => exact ⟨[],rfl⟩
    | cons i l =>
      let rem := i :: l
      have non : rem ≠ [] := by simp [rem]
      let v := rem.maxOn rank non
      have eligible : v ∈ sinks g rem := mem_sinks.mpr ⟨List.maxOn_mem, fun j hj arc =>
        (Nat.not_lt_of_ge (List.le_apply_maxOn_of_mem hj)) (forward _ _ arc)⟩
      have sn := List.ne_nil_of_mem eligible
      let x := (sinks g rem).minOn (fun k => f k (rem.map p).sum) sn
      have hx : x ∈ rem := (mem_sinks.mp List.minOn_mem).1
      have small : (rem.erase x).length ≤ fuel := by
        rw [List.length_erase_of_mem hx]; exact Nat.sub_le_of_le_add enough
      obtain ⟨q,hq⟩ := ih _ small
      refine ⟨q ++ [x], ?_⟩
      rw [schedule.go]; change (do
        let z ← (sinks g rem).minOn? (fun k => f k (rem.map p).sum)
        let a ← schedule.go g p f fuel (rem.erase z)
        pure (a ++ [z])) = _
      rw [List.minOn?_eq_some_minOn sn]; change (schedule.go g p f fuel (rem.erase x)).bind _ = _
      rw [hq]; rfl

private abbrev Ordered (g : DirectedAdjacency J) (l : List J) : Prop :=
  l.Pairwise (fun i j => ¬g.Edge j i) ∧ ∀ j ∈ l, ¬g.Edge j j

private lemma choices_order {g : DirectedAdjacency J} {p : J → ℕ} {f : J → ℕ → K}
    {l q : List J} (h : Choices g p f l q) : q.Perm l ∧ Ordered g q := by
  induction h with
  | nil => simp [Ordered]
  | @snoc l q x mem last _ _ ih =>
    obtain ⟨perm,ord,loops⟩ := ih
    have incl {v} (hv : v ∈ q) := List.mem_of_mem_erase (perm.mem_iff.mp hv)
    refine ⟨(List.perm_append_singleton _ _).trans
      ((perm.cons x).trans (List.perm_cons_erase mem).symm),
      List.pairwise_append.mpr ⟨ord, by simp, ?_⟩, ?_⟩
    · rintro a ha b hb; simp only [List.mem_singleton] at hb; subst b; exact last _ (incl ha)
    · intro j hj; rcases List.mem_append.mp hj with hj | hj
      · exact loops _ hj
      · obtain rfl := List.mem_singleton.mp hj; exact last _ mem

private lemma ordered_of_topological {g : DirectedAdjacency J} {q : List J}
    (h : TopologicalSort.IsTopologicalOrder g q) : Ordered g q := by
  refine ⟨List.pairwise_iff_getElem.mpr ?_, fun j _ hj => (Nat.lt_irrefl _) (h.2.2 j j hj)⟩
  intro i j hi hj ij back
  have wrong := h.2.2 _ _ back
  rw [h.1.idxOf_getElem j, h.1.idxOf_getElem i] at wrong; omega

private lemma topo_of_ordered {g : DirectedAdjacency J} {q : List J} (p : q.Perm g.vertices)
    (ord : Ordered g q) : TopologicalSort.IsTopologicalOrder g q := by
  refine ⟨p.nodup_iff.mpr g.vertices_nodup, fun _ => p.mem_iff, ?_⟩
  intro i j edge
  have hi := List.idxOf_lt_length_of_mem (p.mem_iff.mpr (g.vertices_complete i))
  have hj := List.idxOf_lt_length_of_mem (p.mem_iff.mpr (g.vertices_complete j))
  by_contra! reverse
  rcases reverse.eq_or_lt with eq | lt
  · have same : i = j := by
      calc i = q[q.idxOf i] := (List.getElem_idxOf hi).symm
           _ = q[q.idxOf j] := by simp [eq]
           _ = j := List.getElem_idxOf hj
    subst j; exact ord.2 i (p.mem_iff.mpr (g.vertices_complete i)) edge
  · have bad := (List.pairwise_iff_getElem.mp ord.1) _ _ hj hi lt
    exact bad (by simpa only [List.getElem_idxOf] using edge)

private lemma perm_of_topological {g : DirectedAdjacency J} {q : List J}
    (h : TopologicalSort.IsTopologicalOrder g q) : q.Perm g.vertices :=
  (List.perm_ext_iff_of_nodup h.1 g.vertices_nodup).mpr h.2.1

private theorem optimal [OrderBot K] {g : DirectedAdjacency J} {p : J → ℕ} {f : J → ℕ → K}
    (mono : ∀ j, Monotone (f j)) {l q : List J} (h : Choices g p f l q)
    {s : List J} (perm : s.Perm l) (ord : Ordered g s) : peak p f 0 q ≤ peak p f 0 s := by
  induction h generalizing s with
  | nil => obtain rfl := perm.eq_nil; rfl
  | @snoc l q x mem last best prefixChoice ih =>
    have smaller := perm.erase x
    have ord' : Ordered g (s.erase x) := ⟨ord.1.sublist (List.erase_sublist ..),
      fun j hj => ord.2 _ (List.mem_of_mem_erase hj)⟩
    have prefixBound := (ih smaller ord').trans (peak_erase mono x s 0)
    have total : ((q.map p).sum + p x) = (l.map p).sum := by
      have pm := (choices_order (Choices.snoc mem last best prefixChoice)).1
      simpa using (pm.map p).sum_eq
    rw [peak_append]; simp only [peak, Nat.zero_add, max_bot_right, total]
    apply max_le prefixBound
    have nonempty : s ≠ [] := List.ne_nil_of_mem (perm.mem_iff.mpr mem)
    induction s using List.reverseRecOn with
    | nil => contradiction
    | append_singleton u y =>
      have memY : y ∈ l := perm.mem_iff.mp (by simp)
      have ey : Sink g l y := by
        intro z hz; have all := perm.mem_iff.mpr hz
        rcases List.mem_append.mp all with hz | hz
        · exact (List.pairwise_append.mp ord.1).2.2 z hz y (by simp)
        · have eq : z = y := List.mem_singleton.mp hz
          subst z; exact ord.2 _ (by simp)
      have len := (perm.map p).sum_eq
      have val := best y memY ey
      rw [peak_append]; simp only [peak, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add,
        max_bot_right] at len ⊢
      exact val.trans (len ▸ le_max_right ..)

/-- **Lawler's output is an attained minimax optimum.** For any nondecreasing job costs,
all minimizing backward tie choices give a topological schedule whose peak cost is the
least over all topological orders and all nonnegative integer idle gaps before individual jobs.
A gap is charged to the job following it, so its completion time includes both the wait
and its processing time.

Source: Lawler (1973), *Optimal Sequencing of a Single Machine Subject to Precedence
Constraints*. Correctness against arbitrary feasible orders and idle gaps is proved here. -/
theorem Choices.isLeast [OrderBot K] {g : DirectedAdjacency J} {p : J → ℕ} {f : J → ℕ → K}
    {q : List J} (h : Choices g p f g.vertices q) (mono : ∀ j, Monotone (f j)) :
    TopologicalSort.IsTopologicalOrder g q ∧ IsLeast
      {z : K | ∃ s : List J, TopologicalSort.IsTopologicalOrder g s ∧ ∃ idle : J → ℕ,
        peak (fun j => idle j + p j) f 0 s = z} (peak p f 0 q) := by
  obtain ⟨perm,ord⟩ := choices_order h
  have topo := topo_of_ordered perm ord
  refine ⟨topo, ⟨⟨q,topo,fun _ => 0,by simp⟩,?_⟩⟩
  rintro _ ⟨s,hs,idle,rfl⟩
  exact (optimal mono h (perm_of_topological hs) (ordered_of_topological hs)).trans
    (peak_mono mono (fun _ => Nat.le_add_left ..) s le_rfl)

/-- **An acyclic input always yields a certified Lawler order.** The existing topological
sort supplies only a proof that a rank increasing along edges exists. The executable
uses changing terminal costs, not FIFO topological order, to choose among sinks.

Source: Lawler (1973), *Optimal Sequencing of a Single Machine Subject to Precedence
Constraints*. Totality and the graph-interface connection are proved here. -/
theorem schedule_complete [Hashable J] (g : DirectedAdjacency J) (p : J → ℕ) (f : J → ℕ → K)
    (dag : TopologicalSort.IsAcyclic g) :
    ∃ q, schedule g p f = some q ∧ Choices g p f g.vertices q := by
  obtain ⟨s,ok⟩ := TopologicalSort.acyclic_implies_success g dag
  have rank := (TopologicalSort.success_isTopologicalOrder g s ok).2.2
  obtain ⟨q,hq⟩ := run_exists_of_rank g p f s.idxOf rank _ g.vertices le_rfl
  exact ⟨q,hq,sound_run _ _ _ hq⟩

/-- **Failure means no topological schedule exists.** This criterion does not require
costs to be monotone: eligibility depends only on the remaining precedence arcs, not
on which eligible job wins the cost comparison.

Source: Lawler (1973), *Optimal Sequencing of a Single Machine Subject to Precedence
Constraints*. The failure criterion for the optional result is proved here. -/
theorem schedule_eq_none_iff (g : DirectedAdjacency J) (p : J → ℕ) (f : J → ℕ → K) :
    schedule g p f = none ↔ ¬ ∃ q, TopologicalSort.IsTopologicalOrder g q := by
  constructor
  · rintro failed ⟨q,hq⟩
    obtain ⟨s,ok⟩ := run_exists_of_rank g p f q.idxOf hq.2.2 _ g.vertices le_rfl
    change schedule g p f = some s at ok; rw [failed] at ok; contradiction
  · intro no
    cases h : schedule g p f with
    | none => rfl
    | some q =>
      obtain ⟨perm,ord⟩ := choices_order (sound_run _ _ _ (show schedule.go g p f _ _ = _ from h))
      exact (no ⟨q,topo_of_ordered perm ord⟩).elim

/-- **A returned schedule minimizes peak cost for nondecreasing completion costs.** If
each job’s cost is nondecreasing in its completion time, executing the returned order without
idle time attains the minimum over all topological orders and nonnegative integer idle gaps.
All jobs are initially available and run without preemption.

Source: Lawler (1973), *Optimal Sequencing of a Single Machine Subject to Precedence
Constraints*. The executable correctness statement is proved here. -/
theorem schedule_isLeast [OrderBot K] {g : DirectedAdjacency J} {p : J → ℕ} {f : J → ℕ → K}
    {q : List J} (out : schedule g p f = some q) (mono : ∀ j, Monotone (f j)) :
    TopologicalSort.IsTopologicalOrder g q ∧ IsLeast
      {z : K | ∃ s : List J, TopologicalSort.IsTopologicalOrder g s ∧ ∃ idle : J → ℕ,
        peak (fun j => idle j + p j) f 0 s = z} (peak p f 0 q) :=
  (sound_run _ _ _ (show schedule.go g p f _ _ = _ from out)).isLeast mono

/-- **Signed lateness as a completion cost.** Subtract the job's integer due date from
its completion time, without truncating at zero. Bottom is used only for the maximum
over an empty schedule, not as a substitute for negative lateness.

Source: Lawler (1973), *Optimal Sequencing of a Single Machine Subject to Precedence
Constraints*. The signed specialization of the regular cost model is given here. -/
def lateness (due : J → ℤ) (j : J) (t : ℕ) : WithBot ℤ := ↑((t : ℤ) - due j)

/-- **Agreement with single-machine maximum lateness.** On a complete duplicate-free
schedule, taking peak signed late cost gives exactly the library's `maxLateness` for
integer-valued processing times obtained by casting the natural durations. This includes
the empty schedule and schedules with negative maximum lateness.

Source: Lawler (1973), *Optimal Sequencing of a Single Machine Subject to Precedence
Constraints*. This representation equality is proved here. -/
theorem peak_lateness_eq_maxLateness [Fintype J] (p : J → ℕ) (d : J → ℤ) {q : List J}
    (full : IsSchedule q) :
    peak p (lateness d) 0 q = maxLateness (fun j => (p j : ℤ)) d q := by
  apply eq_of_forall_ge_iff; intro B
  rw [peak_le_iff_completionTime p _ full.1, maxLateness_le_iff]
  simp only [full.2, true_implies, Nat.zero_add, lateness, completionTime,
    Nat.cast_list_sum, List.map_map, Function.comp_def]

omit [DecidableEq J] in
/-- **The eligible job with latest due date minimizes terminal lateness.** At a common
completion horizon the comparison of two latenesses is precisely the reverse comparison
of their due dates. Thus equal due dates allow either backward choice.

Source: Lawler (1973), *Optimal Sequencing of a Single Machine Subject to Precedence
Constraints*. The lateness comparison follows here by subtraction. -/
theorem lateness_le_iff (d : J → ℤ) (x y : J) (t : ℕ) :
    lateness d x t ≤ lateness d y t ↔ d y ≤ d x := by simp [lateness]; omega

/-- **Minimum maximum lateness with precedences.** On an acyclic job graph the computed
order minimizes signed maximum lateness among feasible one-machine schedules. In the
backward rule this means placing a latest-due remaining sink last at each step.

Source: Lawler (1973), *Optimal Sequencing of a Single Machine Subject to Precedence
Constraints*. The attainable signed-lateness minimum is proved here. -/
theorem schedule_lateness [Hashable J] (g : DirectedAdjacency J) (p : J → ℕ) (d : J → ℤ)
    (dag : TopologicalSort.IsAcyclic g) : ∃ q, schedule g p (lateness d) = some q ∧
      TopologicalSort.IsTopologicalOrder g q ∧ IsLeast
        {z : WithBot ℤ | ∃ s, TopologicalSort.IsTopologicalOrder g s ∧ ∃ idle : J → ℕ,
          peak (fun j => idle j + p j) (lateness d) 0 s = z} (peak p (lateness d) 0 q) := by
  obtain ⟨q,ok,_⟩ := schedule_complete g p (lateness d) dag
  exact ⟨q,ok,schedule_isLeast ok (fun j x y le => by simpa [lateness] using le)⟩

end Cslib.Algorithms.Lean.Lawler
