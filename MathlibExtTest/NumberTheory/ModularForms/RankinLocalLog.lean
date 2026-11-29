/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinLocalLog

open MetaMathlibExt.RankinLocal

-- The power sums of the four products of `λ = 1` and `μ = i` with their conjugates, at `n = 1`.
example : (1 * (starRingEnd ℂ) 1) ^ 1 + (1 * (starRingEnd ℂ) Complex.I) ^ 1 +
      (Complex.I * (starRingEnd ℂ) 1) ^ 1 + (Complex.I * (starRingEnd ℂ) Complex.I) ^ 1 =
    ((‖(1 : ℂ) ^ 1 + Complex.I ^ 1‖ ^ 2 : ℝ) : ℂ) :=
  four_pow_sum_eq 1 Complex.I 1

-- At `x = 0` the factor is `1 = exp T` with `T ≥ 0`.
example (a b : ℂ) : ∃ T : ℝ, ‖a + b‖ ^ 2 * 0 ≤ T ∧
    ((1 - a * (starRingEnd ℂ) a * (0 : ℝ)) * (1 - a * (starRingEnd ℂ) b * (0 : ℝ)) *
        (1 - b * (starRingEnd ℂ) a * (0 : ℝ)) * (1 - b * (starRingEnd ℂ) b * (0 : ℝ)))⁻¹ =
      (Real.exp T : ℂ) :=
  exists_inv_four_factors_eq_exp le_rfl (by simp) (by simp)
