/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.ChiSquareRatio

/-! # Regression tests for normalized chi-square tail bounds -/

open ProbabilityTheory
open scoped ENNReal

-- For two degrees of freedom per block, the Chernoff product simplifies to `β * (2 - β)`.
example : (chiSquareMeasure 2).prod (chiSquareMeasure 2)
    {z | z.1 / (z.1 + z.2) ≤ (1 / 4 : ℝ)} ≤ ENNReal.ofReal (3 / 4) := by
  have h := chiSquareRatio_measure_le (k := 2) (l := 2) (β := 1 / 2)
    (by decide) (by decide) (by norm_num) (by norm_num)
  norm_num [Real.rpow_one] at h
  exact h

example : (chiSquareMeasure 2).prod (chiSquareMeasure 4)
    {z | (2 / 3 : ℝ) ≤ z.1 / (z.1 + z.2)} ≤ ENNReal.ofReal (1 / 2) := by
  have h := chiSquareRatio_measure_ge (k := 2) (l := 4) (β := 2)
    (by decide) (by decide) (by norm_num) (by norm_num)
  norm_num [Real.rpow_one, Real.rpow_two] at h
  exact h

-- Equality at the feasible range's endpoint still gives zero probability for a non-strict tail.
example : (chiSquareMeasure 1).prod (chiSquareMeasure 1)
    {z | (1 : ℝ) ≤ z.1 / (z.1 + z.2)} = 0 :=
  chiSquareRatio_measure_ge_eq_zero le_rfl

example : (chiSquareMeasure 2).prod (chiSquareMeasure 2)
    {z | z.1 / (z.1 + z.2) ≤ (1 / 4 : ℝ)} ≤ ENNReal.ofReal (Real.exp (-(1 / 8))) := by
  have h := chiSquareRatio_measure_le_one_sub (k := 2) (l := 2) (ε := 1 / 2)
    (by decide) (by decide) (by norm_num) (by norm_num)
  norm_num at h
  exact h

example : (chiSquareMeasure 2).prod (chiSquareMeasure 2)
    {z | (3 / 4 : ℝ) ≤ z.1 / (z.1 + z.2)} ≤ ENNReal.ofReal (Real.exp (-(1 / 12))) := by
  have h := chiSquareRatio_measure_ge_one_add (k := 2) (l := 2) (ε := 1 / 2)
    (by decide) (by decide) (by norm_num)
  norm_num at h
  exact h
