/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.FiniteSumsFibLucasAddFibBetaPowEqSumGenLucasCoeff
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.NumberTheory.FiniteSumsFibLucasAddFibBetaPowEqSumGenLucasCoeff

open MathlibExt.NumberTheory.FiniteSumsFibLucasWanted MetaMathlibExt

-- At exponent zero, the theorem determines the first Genocchi–Lucas coefficient.
example : genLucasCoeff 0 = 2 * Real.sqrt 5 := by
  have h5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5)
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have h := add_fibBeta_pow_eq_sum_genLucasCoeff 0 0
  simp at h
  have e : (2 : ℝ) * Real.sqrt 5 * ((Real.sqrt 5)⁻¹ * 2⁻¹ * genLucasCoeff 0)
      = genLucasCoeff 0 := by field_simp
  calc genLucasCoeff 0
      = 2 * Real.sqrt 5 * ((Real.sqrt 5)⁻¹ * 2⁻¹ * genLucasCoeff 0) := e.symm
    _ = 2 * Real.sqrt 5 * 1 := by rw [← h]
    _ = 2 * Real.sqrt 5 := by ring

-- At `m = 1` and `x = 0`, the theorem determines the second coefficient.
example : genLucasCoeff 1 = 2 * Real.sqrt 5 * fibBeta := by
  have h5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5)
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have h := add_fibBeta_pow_eq_sum_genLucasCoeff 1 0
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp at h
  have e : (2 : ℝ) * Real.sqrt 5 * ((Real.sqrt 5)⁻¹ * 2⁻¹ * genLucasCoeff 1)
      = genLucasCoeff 1 := by field_simp
  calc genLucasCoeff 1
      = 2 * Real.sqrt 5 * ((Real.sqrt 5)⁻¹ * 2⁻¹ * genLucasCoeff 1) := e.symm
    _ = 2 * Real.sqrt 5 * fibBeta := by rw [← h]

-- From the definition alone: with `G_0 = 0`, `G_1 = 1` and `L_1 = 1`, the first coefficient is
-- `√5^0 * 1 * G_0 * L_1 + 2 * √5 * G_1 = 2√5`.
example : genLucasCoeff 0 = 2 * Real.sqrt 5 := by
  have hX : (2 : PowerSeries ℚ) * PowerSeries.X * (PowerSeries.exp ℚ + 1)⁻¹ =
      (2 * (PowerSeries.exp ℚ + 1)⁻¹) * PowerSeries.X := by ring
  have hG0 : genocchiNumber 0 = 0 := by
    rw [genocchiNumber_eq, genocchiPowerSeries_eq, hX, PowerSeries.coeff_zero_mul_X, mul_zero]
  have hG1 : genocchiNumber 1 = 1 := by
    rw [genocchiNumber_eq, genocchiPowerSeries_eq, hX, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
      map_add, PowerSeries.constantCoeff_exp, map_one, map_ofNat]
    norm_num
  rw [genLucasCoeff]
  simp [hG0, hG1, lucasNumber]

-- At `m = 2` and `x = 1`, all three terms of the sum contribute, with binomial weights `1, 2, 1`.
example : (1 + fibBeta) ^ 2 =
    (1 / (2 * Real.sqrt 5)) * (genLucasCoeff 0 + 2 * genLucasCoeff 1 + genLucasCoeff 2) := by
  rw [add_fibBeta_pow_eq_sum_genLucasCoeff 2 1]
  simp [Finset.sum_range_succ, Nat.choose]

end MathlibExtTest.NumberTheory.FiniteSumsFibLucasAddFibBetaPowEqSumGenLucasCoeff
