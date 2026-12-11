/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Analytic.RealSeriesRecentering
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Real Taylor recentering for the geometric series -/

open Filter Topology Finset

namespace RealSeriesRecenteringTest

private noncomputable def geom (x : ℝ) := (1 - x)⁻¹

private lemma partials (y : ℝ) (hy : |y| < 1) :
    Tendsto (fun N ↦ ∑ n ∈ range N, y ^ n • (1 : ℝ)) atTop (𝓝 (geom (0 + y))) := by
  simpa [geom] using (hasSum_geometric_of_abs_lt_one hy).tendsto_sum_nat

-- Both the zeroth coefficient and the first nontrivial factorial normalization.
example : iteratedDeriv 0 geom 0 = 1 ∧ iteratedDeriv 3 geom 0 = 6 := by
  constructor
  · simpa using Real.iteratedDeriv_eq_factorial_smul_of_power_series
      (by norm_num : (0 : ℝ) < 1) partials 0
  · have h := Real.iteratedDeriv_eq_factorial_smul_of_power_series
      (by norm_num : (0 : ℝ) < 1) partials 3
    norm_num [Nat.factorial] at h
    exact h

example : AnalyticAt ℝ geom (1 / 2) := by
  apply Real.analyticAt_of_power_series_partial_sums (by norm_num : (0 : ℝ) < 1) partials
  norm_num

-- Move from 0 to 1/2, then evaluate a further 1/4 from the new center.
example : HasSum (fun n : ℕ ↦ ((1 / 4 : ℝ) ^ n / n.factorial) *
    iteratedDeriv n geom (1 / 2)) 4 := by
  have h := Real.hasSum_taylor_of_power_series_partial_sums (b := 1 / 2) (x := 3 / 4)
    (by norm_num : (0 : ℝ) < 1) partials (by norm_num) (by norm_num)
  convert h using 2 <;> norm_num [smul_eq_mul, geom]

end RealSeriesRecenteringTest
