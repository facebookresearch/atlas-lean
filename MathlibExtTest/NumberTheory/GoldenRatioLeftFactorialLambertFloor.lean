/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GoldenRatioLeftFactorialLambertTwoParameterBounds
import MathlibExt.NumberTheory.GoldenRatioLeftFactorialLambertKurepaPartialIntegralLambertSequenceBounds

open MetaMathlibExt Real

-- K₁(1) = 1 − e⁻¹ lies strictly between zero and one; the factorial sum is 1.
example : ⌊kurepaPartialIntegral 1 (goldenFactorialExponent 1)⌋ + 1 =
    ∑ k ∈ Finset.range 1, (k.factorial : ℤ) := by
  simp only [goldenFactorialExponent_one, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one]
  have h := sum_factorial_sub_kurepaPartialIntegral 1 1
  norm_num at h
  have hf : ⌊kurepaPartialIntegral 1 1⌋ = 0 := by
    apply Int.floor_eq_iff.mpr
    norm_num
    constructor
    · linarith [exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    · linarith [exp_pos (-1)]
  rw [hf, zero_add]

-- At n = 5 and m = 1 the cutoffs coincide. The one-parameter integral bound and
-- the explicit sum 1 + 1 + 2 + 6 + 24 certify both floors without the floor theorem.
example : ∃ a : ℝ, (5 : ℝ) - 1 ≤ a ∧
    lambertMap (-a / ((5 : ℝ) - 1)) =
      -(1 / ((5 : ℝ) - 1)) * (4 / 7 : ℝ) ^ (1 / ((5 : ℝ) - 1)) ∧
    ⌊kurepaPartialIntegral 5 a⌋ = (33 : ℤ) ∧
    ⌊kurepaPartialIntegral 5 a + 1⌋ = ∑ k ∈ Finset.range 5, (k.factorial : ℤ) := by
  obtain ⟨a, ha, hW⟩ := exists_lambertSequence (n := 5) (by norm_num) (c := 4 / 7)
    (by norm_num) (by norm_num)
  obtain ⟨h₁, h₂⟩ := kurepaPartialIntegral_lambertSequence_bounds 5 le_rfl a ha hW
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h₁ h₂
  refine ⟨a, ha, hW, Int.floor_eq_iff.mpr ?_, ?_⟩
  · norm_num
    exact ⟨by linarith, h₁⟩
  · rw [show (∑ k ∈ Finset.range 5, (k.factorial : ℤ)) = 34 by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]]
    apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨h₂.le, by linarith⟩

example : ⌊kurepaPartialIntegral 1 (goldenFactorialExponent 1)⌋ + 1 = 1 := by
  simpa using leftFactorial_eq_floor_kurepaPartialIntegral.1 1 le_rfl
