/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.KJacobsthalIntegralCompanionKJacobsthalMulEqIntegral
import Mathlib.Tactic.NormNum

/-!
# Tests for the integral representation of k-Jacobsthal numbers at multiples

At $k = 1$, $\ell = 2$ and $n = 1$, both sides are $1$: the left side is the second Jacobsthal
number and the right side is half the integral of the constant function $1$ over $[-1,1]$.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.KJacobsthalIntegral

open MetaMathlibExt

local notation "J[" n "]" => (lucasU (kJacobsthalParams 1) n : ℝ)
local notation "jL[" n "]" => (lucasV (kJacobsthalParams 1) n : ℝ)

-- Compute both sides, without the integral representation theorem.
example : J[2 * 1] = (1 : ℝ) * J[2] / 2 ^ (1 : ℕ) *
    ∫ x in (-1 : ℝ)..1, (jL[2] + Real.sqrt ((1 : ℝ) ^ 2 + 8) * J[2] * x) ^ ((1 : ℤ) - 1) := by
  calc
    J[2 * 1] = 1 := by
      rw [mul_one, lucasU_kJacobsthalParams_two]
      norm_num
    _ = _ := by
      simp only [show (1 : ℤ) - 1 = 0 by decide, zpow_zero, intervalIntegral.integral_const,
        lucasU_kJacobsthalParams_two]
      norm_num

-- Use the public formula at the same indices.
example : J[2 * 1] = (1 : ℝ) * J[2] / 2 ^ (1 : ℕ) *
    ∫ x in (-1 : ℝ)..1, (jL[2] + Real.sqrt ((1 : ℝ) ^ 2 + 8) * J[2] * x) ^ ((1 : ℤ) - 1) := by
  simpa only [Nat.cast_one] using lucasU_kJacobsthal_mul_eq_integral 1 2 1

end MathlibExtTest.NumberTheory.Recurrences.KJacobsthalIntegral
