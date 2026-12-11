/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiRecursiveStructureLucasIntervals

/-!
# Tests for the recursive structure of base phi expansions on Lucas intervals

For `n = 2` the Lucas intervals are `Λ₂ = [3, 4]`, `Λ₃ = [5, 6]` and `Λ₄ = [7, 11]`, and the
shifts are `L₄ = 7`, `L₅ = 11` and `L₆ = 18`. From the base phi expansions `β(4) = 101.01`,
`β(6) = 1010.0001` and `β(8) = 10001.0001` we derive, in each of the six cases of the theorem,
the only possible base phi expansion of the shifted number.
-/

open scoped goldenRatio

namespace MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiRecursiveStructureLucasIntervals

open MetaMathlibExt

-- `β(6) = 1010.0001`, with digits `1` at positions `3`, `1` and `-4`, and `6 ∈ Λ₃`. Case (A)(a)
-- gives `β(6 + L₄) = β(13) = 100010.001001`, case (A)(c) gives
-- `β(6 + L₅) = β(17) = 101010.000001` and case (B)(b) gives `β(6 + L₆) = β(24) = 1001010.000101`.
example (S₁ S₂ S₃ : Finset ℤ) (h₁ : IsBasePhiExpansion 13 S₁) (h₂ : IsBasePhiExpansion 17 S₂)
    (h₃ : IsBasePhiExpansion 24 S₃) :
    S₁ = {5, 1, -3, -6} ∧ S₂ = {5, 3, 1, -6} ∧ S₃ = {6, 3, 1, -4, -6} := by
  have hT : IsBasePhiExpansion 6 {3, 1, -4} := by
    refine ⟨by unfold IsBergmanExpansion; decide, ?_⟩
    have hinv : φ⁻¹ = φ - 1 := by
      rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
      ring
    rw [basePhiValue, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [zpow_neg, zpow_ofNat, ← inv_pow, hinv]
    push_cast
    linear_combination (5 - 2 * φ + φ ^ 2) * Real.goldenRatio_sq
  have h (S : Finset ℤ) := basePhi_recursive_structure_lucas_intervals 2 (by norm_num) 6 _ S hT
  obtain ⟨-, -, -, -, rfl⟩ := (h S₁).1 (by decide) h₁
  obtain ⟨-, -, -, rfl⟩ := (h S₂).2.2.1 (by decide) h₂
  rw [(h S₃).2.2.2.2.1 (by decide) h₃]
  decide

-- `β(4) = 101.01`, with digits `1` at positions `2`, `0` and `-2`, and `4 ∈ Λ₂`. Case (A)(b)
-- gives `β(4 + L₅) = β(15) = 100101.001001`.
example (S : Finset ℤ) (hS : IsBasePhiExpansion 15 S) : S = {5, 2, 0, -3, -6} := by
  have hT : IsBasePhiExpansion 4 {2, 0, -2} := by
    refine ⟨by unfold IsBergmanExpansion; decide, ?_⟩
    have hinv : φ⁻¹ = φ - 1 := by
      rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
      ring
    rw [basePhiValue, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [zpow_neg, zpow_ofNat, ← inv_pow, hinv]
    push_cast
    linear_combination 2 * Real.goldenRatio_sq
  obtain ⟨-, -, rfl⟩ :=
    (basePhi_recursive_structure_lucas_intervals 2 (by norm_num) 4 _ S hT).2.1 (by decide) hS
  decide

-- `β(8) = 10001.0001`, with digits `1` at positions `4`, `0` and `-4`, and `8 ∈ Λ₄`. Case (B)(a)
-- gives `β(8 + L₅) = β(19) = 1000001.000001` and case (B)(c) gives
-- `β(8 + L₆) = β(26) = 1010001.000101`.
example (S₁ S₂ : Finset ℤ) (h₁ : IsBasePhiExpansion 19 S₁) (h₂ : IsBasePhiExpansion 26 S₂) :
    S₁ = {6, 0, -6} ∧ S₂ = {6, 4, 0, -4, -6} := by
  have hT : IsBasePhiExpansion 8 {4, 0, -4} := by
    refine ⟨by unfold IsBergmanExpansion; decide, ?_⟩
    have hinv : φ⁻¹ = φ - 1 := by
      rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
      ring
    rw [basePhiValue, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [zpow_neg, zpow_ofNat, ← inv_pow, hinv]
    push_cast
    linear_combination (6 - 2 * φ + 2 * φ ^ 2) * Real.goldenRatio_sq
  have h (S : Finset ℤ) := basePhi_recursive_structure_lucas_intervals 2 (by norm_num) 8 _ S hT
  obtain ⟨-, -, -, -, rfl⟩ := (h S₁).2.2.2.1 (by decide) h₁
  rw [(h S₂).2.2.2.2.2 (by decide) h₂]
  decide

end MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiRecursiveStructureLucasIntervals
