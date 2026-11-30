/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Parallel.PrecedenceScheduling
import CSLibExt.Scheduling.ProjectNetwork.UniformTickCalendar
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Precedence-constrained list scheduling tests

Use the chain `0 → 1 → 2` and an independent job to check slot boundaries, capacity, blocked
versus avoidable idleness, and the exact weighted span. Also check the empty job set and compare
with Brent's model for unit jobs and Graham's list scheduler for independent jobs.
-/

namespace Cslib.Algorithms.Lean.Parallel

open Cslib.Scheduling.ProjectNetwork

private theorem feasible_iff {J : Type*} {G : Digraph J} {p s : J → ℕ} :
    IsPrecedenceFeasible G p s ↔ (∀ i j, G.Adj i j → s i + p i ≤ s j) := by
  rw [isPrecedenceFeasible_iff_tickToTime (T := ℕ) 0 Nat.zero_lt_one]
  exact ⟨fun h _ _ e => (tickToTime_add_nsmul_le_tickToTime_iff 0 Nat.zero_lt_one).mp (h e),
    fun h i j e => (tickToTime_add_nsmul_le_tickToTime_iff 0 Nat.zero_lt_one).mpr (h i j e)⟩

private theorem acyclic_of_edges_lt {n : ℕ} {G : Digraph (Fin n)}
    (h : ∀ i j, G.Adj i j → i < j) : G.IsAcyclic :=
  Digraph.isAcyclic_iff_wellFounded.mpr (Subrelation.wf (fun hij => h _ _ hij) (measure Fin.val).wf)

private theorem capacity_of_bounded {J : Type*} [Fintype J] {p s : J → ℕ} {T m : ℕ}
    (hFinish : ∀ j, s j + p j ≤ T) (hCap : ∀ t : Fin T, slotLoad p s t ≤ m) :
    ∀ t, slotLoad p s t ≤ m := by
  intro t
  by_cases ht : t < T
  · exact hCap ⟨t, ht⟩
  · have hEmpty := (slotLoad_eq_zero_iff p s t).mpr fun j _ =>
      (hFinish j).trans (Nat.le_of_not_gt ht)
    rw [hEmpty]
    exact Nat.zero_le m

private def graph : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

private instance : DecidableRel graph.Adj := fun i j =>
  inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)))

private theorem edges_lt : ∀ i j, graph.Adj i j → i < j := by decide

private def durations : Fin 4 → ℕ := ![2, 3, 2, 1]
private def starts : Fin 4 → ℕ := ![0, 2, 5, 0]
private def delayedStarts : Fin 4 → ℕ := ![0, 3, 6, 0]

private def schedule : PrecedenceSchedule graph durations 2 where
  start := starts
  duration_pos := by decide
  machines_pos := by decide
  acyclic := acyclic_of_edges_lt edges_lt
  precedence := feasible_iff.mpr (by decide)
  capacity := capacity_of_bounded (T := 7) (by decide) (by decide)

private def delayed : PrecedenceSchedule graph durations 2 where
  start := delayedStarts
  duration_pos := by decide
  machines_pos := by decide
  acyclic := acyclic_of_edges_lt edges_lt
  precedence := feasible_iff.mpr (by decide)
  capacity := capacity_of_bounded (T := 8) (by decide) (by decide)

-- The isolated job finishes at 1, and the second job starts at the first job's finish at 2.
example : slotLoad durations starts 0 = 2 ∧ slotLoad durations starts 1 = 1 ∧
    slotLoad durations starts 2 = 1 ∧ slotLoad durations starts 7 = 0 ∧
    starts 0 + durations 0 = starts 1 := by decide

example : ¬ IsPrecedenceFeasible graph durations ![0, 1, 4, 0] := by
  rw [feasible_iff]
  decide

-- These same starts cannot run on just one machine: two jobs use slot 0.
example (S : PrecedenceSchedule graph durations 1) : S.start ≠ starts := by
  intro h
  have hCap := S.capacity 0
  rw [h] at hCap
  exact (by decide : ¬ slotLoad durations starts 0 ≤ 1) hCap

-- There is spare capacity at slot 1, but job 1 must wait for job 0.
example : slotLoad durations starts 1 < 2 ∧ starts 1 > 1 ∧ graph.Adj 0 1 ∧
    1 < starts 0 + durations 0 := by decide

example : schedule.Greedy := by
  intro t j hWait hReady
  have hStart : ∀ j, starts j < 7 := by decide
  have hCheck : ∀ (t : Fin 7) j, (t : ℕ) < starts j →
      (∀ i, graph.Adj i j → starts i + durations i ≤ t) →
      slotLoad durations starts t = 2 := by decide
  exact hCheck ⟨t, hWait.trans (hStart j)⟩ j hWait hReady

-- Delaying that start by one slot makes job 1 ready and waiting at the finish of job 0.
example : ¬ delayed.Greedy := fun h =>
  (by decide : slotLoad durations delayedStarts 2 ≠ 2)
    (h 2 1 (by decide) (by decide))

private theorem reach_bounds {i j : Fin 4} (h : Relation.TransGen graph.Adj i j) :
    i < j ∧ j < 3 := by
  have hEnd : ∀ i j, graph.Adj i j → j < 3 := by decide
  induction h with
  | single h => exact ⟨edges_lt _ _ h, hEnd _ _ h⟩
  | tail _ h ih => exact ⟨ih.1.trans (edges_lt _ _ h), hEnd _ _ h⟩

-- The span is 2 + 3 + 2, not the total of all four jobs or the length of an edge.
example : PrecedenceSchedule.span graph durations = 7 := by
  refine le_antisymm ((PrecedenceSchedule.span_le_iff graph durations 7).mpr ?_) ?_
  · intro c hChain
    by_cases h3 : (3 : Fin 4) ∈ c
    · have hSub : c ⊆ ({3} : Finset (Fin 4)) := by
        intro j hj
        rw [Finset.mem_singleton]
        by_contra hn
        rcases hChain (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr h3) hn with h | h
        · exact (by decide : ¬ (3 : Fin 4) < 3) (reach_bounds h).2
        · exact (not_lt_of_ge (Fin.le_last j)) (reach_bounds h).1
      exact (Finset.sum_le_sum_of_subset hSub).trans (by decide)
    · have hSub : c ⊆ ({0, 1, 2} : Finset (Fin 4)) := by
        intro j hj
        fin_cases j <;> first | decide | exact (h3 hj).elim
      exact (Finset.sum_le_sum_of_subset hSub).trans (by decide)
  · have hChain : IsChain (Relation.TransGen graph.Adj)
        (↑({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      have e01 : Relation.TransGen graph.Adj 0 1 := .single (by decide)
      have e12 : Relation.TransGen graph.Adj 1 2 := .single (by decide)
      have e02 := e01.trans e12
      have h3Not : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) := by decide
      intro i hi j hj hn
      fin_cases i <;> fin_cases j <;> first
        | exact (hn rfl).elim
        | exact Or.inl e01
        | exact Or.inl e12
        | exact Or.inl e02
        | exact Or.inr e01
        | exact Or.inr e12
        | exact Or.inr e02
        | exact (h3Not hi).elim
        | exact (h3Not hj).elim
    have hLe := (PrecedenceSchedule.span_le_iff graph durations _).mp le_rfl _ hChain
    simpa only [show ∑ j ∈ ({0, 1, 2} : Finset (Fin 4)), durations j = 7 by decide] using hLe

private def emptySchedule : PrecedenceSchedule (⊥ : Digraph (Fin 0)) (fun _ => 1) 1 where
  start j := j.elim0
  duration_pos j := j.elim0
  machines_pos := by decide
  acyclic := acyclic_of_edges_lt fun i => i.elim0
  precedence := feasible_iff.mpr fun i => i.elim0
  capacity := capacity_of_bounded (T := 0) (fun j => j.elim0) (fun t => t.elim0)

example : PrecedenceSchedule.span (⊥ : Digraph (Fin 0)) (fun _ => 1) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  apply (PrecedenceSchedule.span_le_iff _ _ _).mpr
  intro c _
  simpa only [Finset.eq_empty_of_isEmpty c, Finset.sum_empty] using Nat.le_refl 0

example : emptySchedule.Greedy := fun _ j => j.elim0

-- A schedule supplied by Brent's theorem also obeys the weighted capacity rule at duration 1.
private def unitChain : Brent.Dag 2 := ⟨fun j => if j = 1 then [0] else [], by decide⟩

private def unitGraph : Digraph (Fin 2) := ⟨fun i j => i ∈ unitChain.preds j⟩

-- With starts 0 and 1, only the second unit job runs in slot 1.
example : slotLoad (fun _ => 1) (![0, 1] : Fin 2 → ℕ) 1 = 1 ∧
    (Finset.univ.filter fun j => (![0, 1] : Fin 2 → ℕ) j = 1).card = 1 := by decide

example : ∃ S : PrecedenceSchedule unitGraph (fun _ => 1) 1,
    (Finset.univ.sup fun j => S.start j + 1) ≤ 2 := by
  obtain ⟨S, h⟩ := exists_unitSchedule_brent_bound unitChain (m := 1) Nat.zero_lt_one
  refine ⟨S, ?_⟩
  simpa only [Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.add_zero] using h

-- Without precedence, Graham's one-machine list scheduler places durations 2 and 3 in order.
-- The second job is ready from slot zero but can wait while the first job runs.
private def independent : PrecedenceSchedule (⊥ : Digraph (Fin 2)) (![2, 3]) 1 where
  start := ![0, 2]
  duration_pos := by decide
  machines_pos := by decide
  acyclic := acyclic_of_edges_lt fun _ _ h => False.elim h
  precedence := feasible_iff.mpr fun _ _ h => False.elim h
  capacity := capacity_of_bounded (T := 5) (by decide) (by decide)

example : (Scheduling.listSchedule 1 [2, 3]).ret 0 = [2, 3] := by decide +kernel

-- The public translation retains the second occurrence and starts it after the first.
example :
    let σ := (Scheduling.listSchedule 1 [2, 3]).ret
    ∃ S : PrecedenceSchedule (⊥ : Digraph (Σ i : Fin 1, Fin (σ i).length))
        (fun j => (σ j.1)[j.2.val]) 1,
      S.start ⟨0, ⟨1, by decide +kernel⟩⟩ = 2 := by
  obtain ⟨S, hStart⟩ := exists_precedenceSchedule_listSchedule (m := 1) [2, 3] (by simp)
  exact ⟨S, (hStart _).trans (by decide +kernel)⟩

-- Client use: a waiting job whose predecessors are finished forces a full slot.
example : slotLoad (![2, 3] : Fin 2 → ℕ) independent.start 1 = 1 := by
  have hCheck : ∀ (t : Fin 2) (j : Fin 2), (t : ℕ) < independent.start j →
      slotLoad (![2, 3] : Fin 2 → ℕ) independent.start t = 1 := by decide
  have hGreedy : independent.Greedy := by
    intro t j hj _
    have hMax : ∀ j, independent.start j ≤ 2 := by decide
    exact hCheck ⟨t, hj.trans_le (hMax j)⟩ j hj
  exact hGreedy 1 1 (by decide) (fun _ h => False.elim h)

#print axioms PrecedenceSchedule
#print axioms PrecedenceSchedule.Greedy
#print axioms PrecedenceSchedule.span
#print axioms slotLoad
#print axioms slotLoad_eq_zero_iff
#print axioms slotLoad_unit
#print axioms PrecedenceSchedule.span_le_iff
#print axioms exists_unitSchedule_brent_bound
#print axioms exists_precedenceSchedule_listSchedule

end Cslib.Algorithms.Lean.Parallel
