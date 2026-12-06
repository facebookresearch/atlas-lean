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

-- At the first positive degree, the two coefficients are `2√5` and `2√5 β`.
-- Their contributions cancel at `x = -β`, without the vanishing theorem.
example : ∑ n ∈ Finset.range (1 + 1),
    (Nat.choose 1 n : ℝ) * genLucasCoeff n * (-fibBeta) ^ (1 - n) = 0 := by
  norm_num [Finset.sum_range_succ, genLucasCoeff_eq]

-- Degree zero is excluded: its sole contribution is nonzero.
example : (∑ n ∈ Finset.range (0 + 1),
    (Nat.choose 0 n : ℝ) * genLucasCoeff n * (-fibBeta) ^ (0 - n)) ≠ 0 := by
  simp [genLucasCoeff_eq]

-- At `m = 2` and `x = 1`, all three terms of the sum contribute, with binomial weights `1, 2, 1`.
example : (1 + fibBeta) ^ 2 =
    (1 / (2 * Real.sqrt 5)) * (genLucasCoeff 0 + 2 * genLucasCoeff 1 + genLucasCoeff 2) := by
  rw [add_fibBeta_pow_eq_sum_genLucasCoeff 2 1]
  simp [Finset.sum_range_succ, Nat.choose]

-- API client: the specialization at degree two has binomial weights `1, 2, 1`.
example : genLucasCoeff 0 * (-fibBeta) ^ 2 + 2 * genLucasCoeff 1 * (-fibBeta) +
    genLucasCoeff 2 = 0 := by
  simpa [Finset.sum_range_succ, Nat.choose] using
    sum_genLucasCoeff_neg_fibBeta 2 (by norm_num)

end MathlibExtTest.NumberTheory.FiniteSumsFibLucasAddFibBetaPowEqSumGenLucasCoeff
