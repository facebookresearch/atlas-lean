/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingOpposingForestsDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingOpposingForests

open PrecedenceConstrainedScheduling (PrecedenceConstrainedSchedulingInstance
  PrecedenceConstrainedSchedulingFeasible Task taskLength Prec running)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PrecedenceConstrainedSchedulingInstance) :
    precedenceConstrainedSchedulingOpposingForestsDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecedenceConstrainedScheduling.PrecedenceConstrainedSchedulingFeasible i := by
  simp [precedenceConstrainedSchedulingOpposingForestsDec, bitDecode_bitEncode]

/-- Arcs that increase the task index and never chain admit no cycle, so they give a strict
order. -/
private theorem strictOrder_of_lt (i : PrecedenceConstrainedSchedulingInstance)
    (h : ∀ a ∈ i.2.2.1, a.1 < a.2) (h2 : ∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.2 ≠ b.1) :
    IsStrictOrder (Task i) (Prec i) where
  irrefl _ ha := absurd (h _ ha) (lt_irrefl _)
  trans _ _ _ hab hbc := absurd rfl (h2 _ hab _ hbc)

/-- At most one of two unit tasks runs at any time when they start at `0` and `1`. -/
private theorem staggered (m : ℕ) (arcs : List (ℕ × ℕ)) (D u : ℕ) :
    (running ([1, 1], m, arcs, D) ![0, 1] u).card ≤ 1 := by
  show (running ([1, 1], 0, [], 0) ![0, 1] u).card ≤ 1
  by_cases hu : u ≤ 1
  · interval_cases u <;> decide
  · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ => ?_)).trans_le
      (Nat.zero_le _)
    fin_cases t <;> simp [taskLength] <;> omega

/-- The chain `0 < 1` of unit tasks on `m > 0` processors is well formed for every `D > 0`. -/
private theorem chain_wf (m D : ℕ) (hm : 0 < m) (hD : 0 < D) :
    PrecedenceConstrainedScheduling.WellFormed ([1, 1], m, [(0, 1)], D) :=
  ⟨by simp, hm, by simp, strictOrder_of_lt _ (by simp) (by simp), hD⟩

/-- The chain runs at times `0` and `1` on one processor and ends by `2`. -/
private theorem chain_two (D : ℕ) (hD : 2 ≤ D) :
    PrecedenceConstrainedSchedulingFeasible ([1, 1], 1, [(0, 1)], D) :=
  ⟨![0, 1], staggered _ _ _, fun t => by fin_cases t <;> simp [taskLength] <;> omega,
    fun t t' h => by fin_cases t <;> fin_cases t' <;> simp_all [Prec, taskLength]⟩

/-- With deadline `1` both tasks start at `0`, so task `1` does not follow task `0`. -/
private theorem chain_one : ¬ PrecedenceConstrainedSchedulingFeasible ([1, 1], 1, [(0, 1)], 1) := by
  rintro ⟨σ, -, hD, hP⟩
  have h := hP 0 1 (by simp [Prec])
  have e := hD 1
  simp [taskLength] at h e
  omega

/-- The chain `0 < 1` is an out-forest: take no task into the in-forest part `A`. -/
private theorem chain_forest (m D : ℕ) : IsOpposingForest ([1, 1], m, [(0, 1)], D) := by
  refine ⟨∅, by simp, by simp, fun t' _ a b ha hb => ?_⟩
  have h1 := ha.1
  have h2 := hb.1
  simp [Prec] at h1 h2
  exact Fin.ext (by omega)

/-- The chain on one processor with deadline `2` is accepted. -/
example : precedenceConstrainedSchedulingOpposingForestsDec (bitEncode (([1, 1], 1, [(0, 1)], 2) :
    PrecedenceConstrainedSchedulingInstance)) = true := by
  have hw : WellFormed (([1, 1], 1, [(0, 1)], 2) : PrecedenceConstrainedSchedulingInstance) :=
    ⟨chain_wf 1 2 Nat.one_pos (by decide), chain_forest 1 2⟩
  simp [precedenceConstrainedSchedulingOpposingForestsDec, bitDecode_bitEncode, hw,
    chain_two 2 (by decide)]

/-- With deadline `1` both tasks start at `0`, so the well-formed chain is rejected. -/
example : WellFormed (([1, 1], 1, [(0, 1)], 1) : PrecedenceConstrainedSchedulingInstance) ∧
    precedenceConstrainedSchedulingOpposingForestsDec (bitEncode (([1, 1], 1, [(0, 1)], 1) :
      PrecedenceConstrainedSchedulingInstance)) = false :=
  ⟨⟨chain_wf 1 1 Nat.one_pos Nat.one_pos, chain_forest 1 1⟩, by
    simp [precedenceConstrainedSchedulingOpposingForestsDec, bitDecode_bitEncode, chain_one]⟩

/-- Task `2` with the two immediate predecessors `0` and `1` is an in-tree: with every task in
`A` it is an opposing forest. -/
example : IsOpposingForest ([1, 1, 1], 2, [(0, 2), (1, 2)], 2) := by
  refine ⟨Set.univ, by simp, fun t _ a b ha hb => ?_, by simp⟩
  have h1 := ha.1
  have h2 := hb.1
  simp [Prec] at h1 h2
  exact Fin.ext (by omega)

/-- The order `0 < 2`, `1 < 2`, `1 < 3` (an "N"). -/
private abbrev nShape : PrecedenceConstrainedSchedulingInstance :=
  ([1, 1, 1, 1], 2, [(0, 2), (1, 2), (1, 3)], 2)

/-- In `nShape`, `a < b` for a listed pair is immediate, since no pair chains. -/
private theorem nShape_immediate (a b : Task nShape) (h : Prec nShape a b) :
    ImmediatePredecessor nShape a b :=
  ⟨h, fun c ⟨h1, h2⟩ => by simp [Prec] at h1 h2; omega⟩

/-- The "N" is no opposing forest: it is connected, so `A` holds all of it or none of it; then
task `1` has the two immediate successors `2` and `3`, or task `2` has the two immediate
predecessors `0` and `1`. Two processors still run it by `2`, so only well-formedness
rejects it. -/
example : PrecedenceConstrainedScheduling.WellFormed nShape ∧
    PrecedenceConstrainedSchedulingFeasible nShape ∧ ¬ WellFormed nShape := by
  refine ⟨⟨by simp, by decide, by simp, strictOrder_of_lt _ (by simp) (by simp), by decide⟩,
    ⟨![0, 0, 1, 1], fun u => ?_, by unfold taskLength; decide,
      fun t t' h => by fin_cases t <;> fin_cases t' <;> simp_all [Prec, taskLength]⟩, ?_⟩
  · rcases (show u = 0 ∨ u = 1 ∨ 2 ≤ u by omega) with rfl | rfl | hu
    · decide
    · decide
    · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ => ?_)).trans_le
        (Nat.zero_le _)
      fin_cases t <;> simp [taskLength] <;> omega
  rintro ⟨-, A, hc, hin, hout⟩
  have p02 : Prec nShape 0 2 := by simp [Prec]
  have p12 : Prec nShape 1 2 := by simp [Prec]
  have p13 : Prec nShape 1 3 := by simp [Prec]
  by_cases h1 : (1 : Task nShape) ∈ A
  · exact absurd (hin 1 h1 2 3 (nShape_immediate _ _ p12) (nShape_immediate _ _ p13))
      (by decide)
  · have h2 : (2 : Task nShape) ∉ A := fun h => h1 ((hc 1 2 p12).2 h)
    exact absurd (hout 2 h2 0 1 (nShape_immediate _ _ p02) (nShape_immediate _ _ p12))
      (by decide)

/-- A task of length `2` is malformed, although it alone ends by `2`. -/
example : PrecedenceConstrainedSchedulingFeasible ([2], 1, [], 2) ∧
    ¬ WellFormed (([2], 1, [], 2) : PrecedenceConstrainedSchedulingInstance) :=
  ⟨⟨fun _ => 0, fun u => (Finset.card_le_univ _).trans (by simp), by unfold taskLength; decide,
    by unfold Prec; decide⟩, fun h => absurd (h.1.1 2 (by simp)) (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : precedenceConstrainedSchedulingOpposingForestsDec [true] = false := by
  have h : bitDecode (α := PrecedenceConstrainedSchedulingInstance) [true] = none := rfl
  simp [precedenceConstrainedSchedulingOpposingForestsDec, h]

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingOpposingForests
