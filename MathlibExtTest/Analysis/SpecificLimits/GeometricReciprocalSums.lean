/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecificLimits.GeometricReciprocalSums

/-! Tests for the explicit estimates of harmonic numbers and of geometrically weighted reciprocal
sums: the constant `K_q`, the estimates at small arguments, where both sides are explicit, and the
asymptotic statements at `q = 1/2`. -/

open Real Finset Filter Asymptotics

namespace MathlibExtTest.Analysis.SpecificLimits.GeometricReciprocalSums

/-- `K_0 = ∑ m² 0 ^ m = 0`: every term vanishes (`0 ^ 0 = 1`, but `0² = 0`). -/
example : sqGeomSum 0 = 0 := by
  unfold sqGeomSum
  convert tsum_zero with m
  rcases m with _ | m <;> simp

/-- Partial sums of `∑ m² q ^ m` are bounded by `K_q`: `0 + 1/2 + 1 = 3/2 ≤ K_{1/2}`. -/
example : (3 : ℝ) / 2 ≤ sqGeomSum (1 / 2) := by
  have h := sum_range_sq_mul_pow_le_sqGeomSum (q := 1 / 2) (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- At `n = 1`: `|1 - log 1 - γ - 1/2| ≤ 1`. -/
example : |(harmonic 1 : ℝ) - log (1 : ℕ) - eulerMascheroniConstant - 1 / (2 * (1 : ℕ))| ≤
    1 / ((1 : ℕ) : ℝ) ^ 2 :=
  abs_harmonic_sub_log_sub_eulerMascheroniConstant_sub_le le_rfl

/-- At `n = 1` the sum is empty: `|log (1 - q)| ≤ q / (1 - q)`. -/
example : |∑ k ∈ Ico (1 : ℕ) 1, (1 / 2 : ℝ) ^ k / (k : ℝ) + log (1 - 1 / 2)| ≤
    (1 / 2 : ℝ) ^ 1 / (1 - 1 / 2) :=
  abs_sum_Ico_pow_div_add_log_le (by norm_num) (by norm_num) le_rfl

/-- At `n = 0` the sums are empty and the estimates hold with room to spare. -/
example : |∑ m ∈ range 0, (1 / 2 : ℝ) ^ m / (3 + m) - 1 / ((1 - 1 / 2) * 3)| ≤
    (1 / 2 : ℝ) ^ 0 / ((1 - 1 / 2) * 3) + sqGeomSum (1 / 2) / 3 ^ 2 :=
  abs_sum_range_pow_div_add_sub_le (by norm_num) (by norm_num) (by norm_num) 0

example : |∑ m ∈ range 3, (1 / 2 : ℝ) ^ m / (3 - m) - 1 / ((1 - 1 / 2) * 3)| ≤
    (1 / 2 : ℝ) ^ 3 / ((1 - 1 / 2) * 3) + 2 * sqGeomSum (1 / 2) / 3 ^ 2 :=
  abs_sum_range_pow_div_sub_sub_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The asymptotic statements, at `q = 1/2`. -/
example : (fun N : ℕ => (N : ℝ) * ((harmonic (N - 1) : ℝ) - log N - eulerMascheroniConstant +
    1 / (2 * N))) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) :=
  isBigO_harmonic_pred_sub_log

example : (fun N : ℕ => (N : ℝ) * ∑ j ∈ Ico 1 N, (1 / 2 : ℝ) ^ j / ((N : ℝ) - j) -
    1 / 2 / (1 - 1 / 2)) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) :=
  isBigO_sum_Ico_pow_div_sub_sub (by norm_num) (by norm_num)

example : (fun N : ℕ => (N : ℝ) * (∑ j ∈ Ico 1 N, (1 / 2 : ℝ) ^ j / j + log (1 - 1 / 2))) =O[atTop]
    (fun N : ℕ => (N : ℝ)⁻¹) :=
  isBigO_sum_Ico_pow_div_add_log (by norm_num) (by norm_num)

/-- The explicit bound for `∑_{j=1}^{i} q ^ (i - j) / (N - j)`, at `N = 3`, `i = 1`, `q = 1/2`. -/
example := abs_sum_low_pow_div_sub_le (q := 1 / 2) (N := 3) (i := 1) (by norm_num) (by norm_num)
  (by norm_num)

end MathlibExtTest.Analysis.SpecificLimits.GeometricReciprocalSums
