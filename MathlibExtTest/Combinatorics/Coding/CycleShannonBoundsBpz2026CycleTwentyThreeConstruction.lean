/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleTwentyThreeConstruction
import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleTwentyThreeAlphabet
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Tests for the twenty-three-cycle construction

Check the exact alphabet fibers, and verify the size and independence of the lifted words
of one concrete coset word. Check that the construction can be used as a capacity witness.
-/

namespace MathlibExtTest.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleTwentyThreeConstruction

open MathlibExt.Combinatorics.Coding.CycleGraphCode
open MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

example (b : ZMod 23) : bpzC23Project b = 0 ↔ b = 0 ∨ b = 2 := by
  simpa using bpzC23Project_eq_iff 0 b

example (b : ZMod 23) : bpzC23Project b = 20 ↔ b = 1 ∨ b = 22 := by
  simpa [show (20 : ZMod 21) ≠ 0 by decide +kernel] using bpzC23Project_eq_iff 20 b

example (b : ZMod 23) : bpzC23Project b = 19 ↔ b = 21 := by
  rw [bpzC23Project_eq_iff, ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel)]
  rfl

-- The coset `(0, 2)` at `(u, v) = (20, 0)` gives `(20, 0, 0, 0)`, with two lifts
-- in every coordinate.
private def liftedWord : Finset (Fin 4 → ZMod 23) :=
  Fintype.piFinset (![({1, 22} : Finset (ZMod 23)), {0, 2}, {0, 2}, {0, 2}])

example (w : Fin 4 → ZMod 23) :
    w ∈ liftedWord ↔ ∀ i, bpzC23Project (w i) = (![20, 0, 0, 0] : Fin 4 → ZMod 21) i := by
  simp only [liftedWord, Fintype.mem_piFinset, Fin.forall_fin_succ, Fin.forall_fin_zero,
    Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.mem_insert,
    Finset.mem_singleton, bpzC23Project_eq_iff, ite_true, eq_self,
    ite_eq_right (show (20 : ZMod 21) ≠ 0 by decide +kernel), and_true]

example : liftedWord.card = 16 := by
  rw [liftedWord, Fintype.card_piFinset, Fin.prod_univ_four]
  decide +kernel

example : IsCycleCode 23 liftedWord := by
  apply isCycleCode_iff_eq_of_confusable.mpr
  intro a ha b hb hab
  simp only [liftedWord, Fintype.mem_piFinset] at ha hb
  have h0 : ∀ x ∈ ({0, 2} : Finset (ZMod 23)), ∀ y ∈ ({0, 2} : Finset (ZMod 23)),
      (x - y = -1 ∨ x - y = 0 ∨ x - y = 1) → x = y := by decide +kernel
  have h20 : ∀ x ∈ ({1, 22} : Finset (ZMod 23)), ∀ y ∈ ({1, 22} : Finset (ZMod 23)),
      (x - y = -1 ∨ x - y = 0 ∨ x - y = 1) → x = y := by decide +kernel
  funext i
  fin_cases i
  · exact h20 _ (ha 0) _ (hb 0) (hab 0)
  · exact h0 _ (ha 1) _ (hb 1) (hab 1)
  · exact h0 _ (ha 2) _ (hb 2) (hab 2)
  · exact h0 _ (ha 3) _ (hb 3) (hab 3)

-- The one-letter words 0 and 2 are distinct and nonconfusable modulo 23.
example : (2 : ENNReal) ≤ shannonCapacityCycle 23 := by
  let A : Finset (Fin 1 → ZMod 23) := {fun _ ↦ 0, fun _ ↦ 2}
  have hcard : A.card = 2 := by decide +kernel
  have hcode : IsCycleCode 23 A := by
    apply isCycleCode_iff_eq_of_confusable.mpr
    intro a ha b hb hab
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact False.elim ((by decide +kernel : ¬((0 : ZMod 23) - 2 = -1 ∨
        (0 : ZMod 23) - 2 = 0 ∨ (0 : ZMod 23) - 2 = 1)) (hab 0))
    · exact False.elim ((by decide +kernel : ¬((2 : ZMod 23) - 0 = -1 ∨
        (2 : ZMod 23) - 0 = 0 ∨ (2 : ZMod 23) - 0 = 1)) (hab 0))
    · rfl
  have h := cycleConstruction_implies_lowerBound 23 1 2 (by decide) ⟨A, hcode, hcard⟩
  simpa using h

example :
    ENNReal.rpow (bpzC23Pi512.code.toNat : ENNReal) ((2048 : ℝ)⁻¹) ≤
      shannonCapacityCycle 23 :=
  bpz2026CycleTwentyThreeLowerBound

end MathlibExtTest.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleTwentyThreeConstruction
