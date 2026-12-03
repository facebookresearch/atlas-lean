/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KamanoLandenPolyBernoulliGeneralizedMultiplePolylogSumFormula

/-! # Tests for the generalized multiple polylogarithm sum formula -/

namespace MathlibExtTest.NumberTheory.KamanoLandenPolyBernoulliGeneralizedMultiplePolylogSumFormula

open MetaMathlibExt

/-- Landen data with `s = 1`, `g₀` with rows `(1, -1)` and `(1, 0)`, and `g₁` the identity. -/
noncomputable abbrev testData : LandenData := ⟨1, 1, 0, ![1], ![0], ![0], ![1]⟩

-- The sum formula for `k = 1`: the sum has the single term for `[1]`.
example : ∑ c : Composition 1,
    (5 : ℝ) ^ (c.length - 1) • generalizedMultiplePolylog testData ![1] ![2] c.blocks =
    generalizedMultiplePolylog testData (![1] + (5 : ℝ) • ![2]) ![3] [1] :=
  generalizedMultiplePolylog_sum_formula testData ![1] ![2] ![3] 5 1 (by decide)

-- The sum formula for `k = 2`: the terms for `[2]` and `[1, 1]`.
example : ∑ c : Composition 2,
    (3 : ℝ) ^ (c.length - 1) • generalizedMultiplePolylog testData ![1] ![2] c.blocks =
    generalizedMultiplePolylog testData (![1] + (3 : ℝ) • ![2]) ![0] [2] :=
  generalizedMultiplePolylog_sum_formula testData ![1] ![2] ![0] 3 2 (by decide)

-- Independent coefficient checks for the `k = 2` case above, computed from the definitions
-- rather than from the sum formula. In `testData` the form series of `g₁` is the constant `1`,
-- so the coefficient of `X` is the weight of the last recursion step: `β = 1` for `[2]`,
-- `γ = 2` for `[1, 1]`, and `1 + 3 • 2 = 7` for the singleton with combined weight.
example : PowerSeries.coeff 1 (generalizedMultiplePolylog testData ![1] ![2] [2]) = 1 := by
  have h2 : testData.polylogRev ![1] ![2] [2] =
      integralDivX (testData.formSeries ![1] * testData.polylogRev ![1] ![2] [1]) :=
    LandenData.polylogRev.eq_5 _ _ _ 0 []
  rw [generalizedMultiplePolylog, List.reverse_singleton, h2, LandenData.polylogRev.eq_3]
  simp [integralDivX, LandenData.formSeries, landenFormSeries, linearFractionalPoleSeries,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]

example : PowerSeries.coeff 1 (generalizedMultiplePolylog testData ![1] ![2] [1, 1]) = 2 := by
  rw [generalizedMultiplePolylog, show ([1, 1] : List ℕ).reverse = [1, 1] from rfl,
    LandenData.polylogRev.eq_4, LandenData.polylogRev.eq_3]
  simp [integralDivX, LandenData.formSeries, landenFormSeries, linearFractionalPoleSeries,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]

example : PowerSeries.coeff 1
    (generalizedMultiplePolylog testData (![1] + (3 : ℝ) • ![2]) ![0] [2]) = 7 := by
  have h2 : testData.polylogRev (![1] + (3 : ℝ) • ![2]) ![0] [2] =
      integralDivX (testData.formSeries (![1] + (3 : ℝ) • ![2]) *
        testData.polylogRev (![1] + (3 : ℝ) • ![2]) ![0] [1]) :=
    LandenData.polylogRev.eq_5 _ _ _ 0 []
  rw [generalizedMultiplePolylog, List.reverse_singleton, h2, LandenData.polylogRev.eq_3]
  simp [integralDivX, LandenData.formSeries, landenFormSeries, linearFractionalPoleSeries,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  norm_num

end MathlibExtTest.NumberTheory.KamanoLandenPolyBernoulliGeneralizedMultiplePolylogSumFormula
