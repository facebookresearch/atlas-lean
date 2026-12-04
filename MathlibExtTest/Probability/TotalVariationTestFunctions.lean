/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.TotalVariationTestFunctions

/-!
# Tests for the total variation distance as a supremum over bounded test functions

For the Dirac masses at `true` and `false` on `Bool`, `sup_B |μ(B) - ν(B)| = 1`, the test
function `1` on `true` and `-1` on `false` attains the difference of expectations `2 = 2 · 1`,
`{false}` is a Hahn set whose test function `1 - 2 · 1_{false}` is that function and gives `2`,
and the constant test function `1/2` gives `0`, below the bound.
-/

@[expose] public section

namespace MathlibExtTest.TotalVariationTestFunctionsTest

open MeasureTheory MathlibExt.Probability.TotalVariationDistance

-- The test function attaining the bound for two distinct Dirac masses.
example : ∫ b, (if b then (1 : ℝ) else -1) ∂Measure.dirac true -
    ∫ b, (if b then (1 : ℝ) else -1) ∂Measure.dirac false =
      2 * totalVariationDist (Measure.dirac true) (Measure.dirac false) := by
  rw [totalVariationDist_dirac]
  norm_num

-- `2` is the greatest difference of expectations for these two Dirac masses.
example : IsGreatest {d | ∃ g : Bool → ℝ, Measurable g ∧ (∀ ω, |g ω| ≤ 1) ∧
    d = ∫ ω, g ω ∂Measure.dirac true - ∫ ω, g ω ∂Measure.dirac false} 2 := by
  have h := isGreatest_integral_sub_integral (μ := Measure.dirac true)
    (ν := Measure.dirac false)
  rw [totalVariationDist_dirac] at h
  simpa using h

-- `{false}` is a Hahn set of the Dirac masses at `true` and `false`: no mass of `δ_true` lies in
-- it, and no mass of `δ_false` outside it.
theorem isHahnDecomposition_dirac_true_false :
    IsHahnDecomposition (Measure.dirac true) (Measure.dirac false) {false} where
  measurableSet := measurableSet_singleton false
  le_on := by
    rw [Measure.restrict_eq_zero.mpr (by simp)]
    exact Measure.zero_le _
  ge_on_compl := by
    rw [Measure.restrict_eq_zero.mpr (by simp)]
    exact Measure.zero_le _

-- Its test function `1 - 2 · 1_{false}` has expectation `1` under `δ_true` and `-1` under
-- `δ_false`: the difference is `2 TV = 2`.
example : ∫ b, (1 - 2 * ({false} : Set Bool).indicator (1 : Bool → ℝ) b) ∂Measure.dirac true -
    ∫ b, (1 - 2 * ({false} : Set Bool).indicator (1 : Bool → ℝ) b) ∂Measure.dirac false = 2 := by
  rw [integral_sub_integral_eq_two_mul_totalVariationDist isHahnDecomposition_dirac_true_false,
    totalVariationDist_dirac]
  norm_num

-- The constant test function `1/2` gives `0`.
example : ∫ _b, (1 / 2 : ℝ) ∂Measure.dirac true - ∫ _b, (1 / 2 : ℝ) ∂Measure.dirac false = 0 := by
  simp

-- The bound applies to it.
example : ∫ _b, (1 / 2 : ℝ) ∂Measure.dirac true - ∫ _b, (1 / 2 : ℝ) ∂Measure.dirac false ≤
    2 * totalVariationDist (Measure.dirac true) (Measure.dirac false) :=
  integral_sub_integral_le_two_mul_totalVariationDist measurable_const fun _ => by norm_num

end MathlibExtTest.TotalVariationTestFunctionsTest
