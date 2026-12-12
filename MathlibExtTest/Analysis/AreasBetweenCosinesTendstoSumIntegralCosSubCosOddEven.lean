/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.AreasBetweenCosinesTendstoSumIntegralCosSubCosOddEven

/-!
# Tests for alternating cosine integrals at odd frequencies

The positive even multipliers `4`, `2`, and `6` exercise the zero limit and the
nonzero limit with two different scales.

Source: Muhammad Adam Dombrowski and Gregory Dresden, *Areas Between Cosines*,
Journal of Integer Sequences 28 (2025), Article 25.2.3, Lemma 10
(`jis-2025-25.2.3-lem-10`).
-/

namespace MathlibExtTest.Analysis.AreasBetweenCosinesTendstoSumIntegralCosSubCosOddEven

open Real Filter Topology MetaMathlibExt

private noncomputable def alternatingIntegral (q m : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 m,
    ((∫ x in (((l : ℝ) - 1) * π / ((2 * m + 1 : ℝ) - 1))..((l : ℝ) * π / ((2 * m + 1 : ℝ) + 1)),
        (cos (q * x) - cos (q * (2 * m + 1 : ℝ) * x))) -
      ∫ x in ((l : ℝ) * π / ((2 * m + 1 : ℝ) + 1))..((l : ℝ) * π / ((2 * m + 1 : ℝ) - 1)),
        (cos (q * x) - cos (q * (2 * m + 1 : ℝ) * x)))

example : Tendsto (alternatingIntegral 4) atTop (𝓝 0) := by
  have h := tendsto_sum_integral_cos_sub_cos_odd_even (q := 4) (by decide)
  rw [ite_eq_left (show (4 : ℕ) % 4 = 0 by decide)] at h
  exact h

example : Tendsto (alternatingIntegral 2) atTop (𝓝 (4 / π)) := by
  have h := tendsto_sum_integral_cos_sub_cos_odd_even (q := 2) (by decide)
  have hlim : 16 / (((2 : ℕ) : ℝ) ^ 2 * π) = 4 / π := by norm_num; ring
  rw [ite_eq_right (show (2 : ℕ) % 4 ≠ 0 by decide), hlim] at h
  exact h

example : Tendsto (alternatingIntegral 6) atTop (𝓝 (4 / (9 * π))) := by
  have h := tendsto_sum_integral_cos_sub_cos_odd_even (q := 6) (by decide)
  have hlim : 16 / (((6 : ℕ) : ℝ) ^ 2 * π) = 4 / (9 * π) := by norm_num; ring
  rw [ite_eq_right (show (6 : ℕ) % 4 ≠ 0 by decide), hlim] at h
  exact h

end MathlibExtTest.Analysis.AreasBetweenCosinesTendstoSumIntegralCosSubCosOddEven
