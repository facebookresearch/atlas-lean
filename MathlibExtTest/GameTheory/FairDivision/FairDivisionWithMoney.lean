/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.FairDivisionWithMoney
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for fair division with money

One object shared by two players, with every assignment admissible: player `0` bids `3` for the
object and player `1` bids `1`, each bidding `0` for the empty bundle, and the cost is `1`. Giving
the object to player `0` is utilitarian and satisfies the qualification condition; for it, the
contributions `(1, 0)` are envy-free, and the equal contributions `(1/2, 1/2)` are not, since
player `1` then prefers player `0`'s bundle.
-/

namespace MathlibExt.GameTheory.FairDivision.FairDivisionWithMoney

open Finset

/-- The assignment giving the only object to player `0`. -/
private def toZero : Assignment 2 (Fin 1) where
  bundle := ![Set.univ, ∅]
  pairwise_disjoint i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all
  iUnion_bundle := Set.iUnion_eq_univ_iff.2 fun _ => ⟨0, by simp⟩

open Classical in
/-- One object, two players bidding `3` and `1` for it, cost `1`, every assignment admissible. -/
private noncomputable def oneObject : Problem 2 (Fin 1) where
  one_le := by norm_num
  finite_objects := inferInstance
  admissible := Set.univ
  admissible_nonempty := ⟨toZero, trivial⟩
  perm_mem _ _ _ _ _ := trivial
  bid i S := if (0 : Fin 1) ∈ S then ![3, 1] i else 0
  cost := 1

private theorem toZero_isUtilitarian : oneObject.IsUtilitarian toZero := by
  refine ⟨trivial, fun B _ => ?_⟩
  have hcover : (0 : Fin 1) ∈ B.bundle 0 ∨ (0 : Fin 1) ∈ B.bundle 1 := by
    have h : (0 : Fin 1) ∈ ⋃ i, B.bundle i := B.iUnion_bundle ▸ Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have hdisj : ¬ ((0 : Fin 1) ∈ B.bundle 0 ∧ (0 : Fin 1) ∈ B.bundle 1) := fun h =>
    Set.disjoint_left.1 (B.pairwise_disjoint (show (0 : Fin 2) ≠ 1 by decide)) h.1 h.2
  simp only [Fin.sum_univ_two, oneObject, toZero]
  rcases hcover with h | h
  · have h1 : (0 : Fin 1) ∉ B.bundle 1 := fun h' => hdisj ⟨h, h'⟩
    simp [h, h1]
  · have h0 : (0 : Fin 1) ∉ B.bundle 0 := fun h' => hdisj ⟨h', h⟩
    simp [h, h0]

/-- The object's taker pays the whole cost. -/
private noncomputable def takerPays : oneObject.Contributions where
  amount := ![1, 0]
  sum_amount := by simp [Fin.sum_univ_two, oneObject]

/-- The players split the cost equally. -/
private noncomputable def equalSplit : oneObject.Contributions where
  amount := ![1 / 2, 1 / 2]
  sum_amount := by simp [Fin.sum_univ_two, oneObject]; norm_num

example : oneObject.IsUtilitarian toZero := toZero_isUtilitarian

example : oneObject.SatisfiesQualification toZero := by
  intro i
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp [oneObject, toZero]

example : oneObject.IsEnvyFree toZero takerPays := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Problem.utility, oneObject, toZero, takerPays]

example : ¬ oneObject.IsEnvyFree toZero equalSplit := by
  intro h
  have h10 := h 1 0
  simp [Problem.utility, oneObject, toZero, equalSplit] at h10
  linarith

end MathlibExt.GameTheory.FairDivision.FairDivisionWithMoney
