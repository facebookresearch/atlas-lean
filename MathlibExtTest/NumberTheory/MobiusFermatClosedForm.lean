/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MobiusFermatClosedForm
import Mathlib.Tactic.NormNum

/-!
# Tests for `MobiusFermatClosedForm`
-/

open ArithmeticFunction MetaMathlibExt

-- Check `μ_M(3^2 * 7 * 15) = μ_M(945) = (-1)^4 * (4!/(2!1!0!1!) + 2!/(0!0!1!1!)) = 12 + 2 = 14`.
example (μ : ArithmeticFunction ℤ) (hμ : μ * fermatUnitFunction = 1) :
    (μ (3 ^ 2 * 7 ^ 1 * (2 ^ 4 - 1) ^ 1) : ℚ) = 14 := by
  rw [mobiusFermat_three_pow_mul_seven_pow_mul_pow μ hμ (by decide) (by decide) 2 1 1]
  norm_num [Finset.sum_range_succ, Nat.factorial]

-- Check `μ_M(63) = μ_M(3^2 * 7) = (-1)^3 * (3!/(2!1!0!) + 1!/(0!0!1!)) = -(3 + 1) = -4`.
example (μ : ArithmeticFunction ℤ) (hμ : μ * fermatUnitFunction = 1) :
    (μ (3 ^ 2 * 7 ^ 1 * (2 ^ 4 - 1) ^ 0) : ℚ) = -4 := by
  rw [mobiusFermat_three_pow_mul_seven_pow_mul_pow μ hμ (by decide) (by decide) 2 1 0]
  norm_num [Finset.sum_range_succ, Nat.factorial]

-- Check `Λ_M(63) = (-1)^2 * (2!/(2!1!0!) + 0!/(0!0!1!)) * log 63 = 2 log 63`.
example (μ : ArithmeticFunction ℤ) (hμ : μ * fermatUnitFunction = 1) :
    ((μ : ArithmeticFunction ℝ) * (fermatUnitFunction : ArithmeticFunction ℝ).pmul log)
        (3 ^ 2 * 7 ^ 1 * (0 : ℕ →₀ ℕ).prod fun n m => (2 ^ n - 1) ^ m) =
      2 * Real.log (63 : ℕ) := by
  rw [vonMangoldtFermat_closed_form μ hμ 2 1 0 (by simp)]
  norm_num [Finset.sum_range_succ, Nat.factorial]
