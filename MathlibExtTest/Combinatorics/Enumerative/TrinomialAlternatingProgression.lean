/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TrinomialAlternatingProgression
import MathlibExt.Combinatorics.Enumerative.TrinomialCoefficientRationalSeries
import MathlibExt.Combinatorics.Enumerative.TrinomialEvenGenerating
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

private theorem rowZero (k : ℕ) (hk : 0 < k) : trinomialCoefficient 0 k = 0 := by
  have h := trinomialCoefficient_eq_coeff 0 k
  have h0 : (trinomialCoefficient 0 k : ℚ) = 0 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, zero_pow hk.ne'] using h
  exact_mod_cast h0

private theorem rowOneAtZero : trinomialCoefficient 1 0 = 1 := by
  have h := eval_trinomial_row 1 0
  norm_num [Finset.sum_range_succ] at h
  exact_mod_cast h.symm

private theorem rowOneAtTwo : trinomialCoefficient 1 2 = 1 := by
  have h := trinomialCoefficient_absorption 1 2 (by decide)
  norm_num [rowZero 1 (by decide), trinomialCoefficient_zero_zero] at h
  exact h

private theorem rowOneAbove (k : ℕ) (hk : 2 < k) : trinomialCoefficient 1 k = 0 := by
  have h := trinomialCoefficient_absorption 1 k (by decide)
  have h1 : 1 ≤ k := by omega
  have h2 : 2 ≤ k := by omega
  have h0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp only [Nat.cast_one, div_one, Nat.sub_self, ite_eq_left h1, ite_eq_left h2,
    rowZero (k - 1) (by omega), rowZero (k - 2) (by omega), Nat.cast_zero, mul_zero, add_zero] at h
  exact_mod_cast (mul_eq_zero.mp h).resolve_left h0

-- The even residue includes the constant and quadratic terms with opposite signs.
example : (∑ k ∈ range (2 * 1 + 1), (trinomialCoefficient 1 (0 + 2 * k) : ℝ) * (-1) ^ k) = 0 := by
  norm_num [sum_range_succ, rowOneAtZero, rowOneAtTwo, rowOneAbove 4 (by decide)]

-- The odd residue has only the linear term in this row.
example : (∑ k ∈ range (2 * 1 + 1), (trinomialCoefficient 1 (1 + 2 * k) : ℝ) * (-1) ^ k) = 1 := by
  norm_num [sum_range_succ, trinomialCoefficient_one_one, rowOneAbove 3 (by decide),
    rowOneAbove 5 (by decide)]

private theorem cos_three_halves : Real.cos (Real.pi * 3 / 2) = 0 := by
  rw [show Real.pi * 3 / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two,
    neg_zero]

private theorem cos_five_halves : Real.cos (Real.pi * 5 / 2) = 0 := by
  rw [show Real.pi * 5 / 2 = Real.pi / 2 + 2 * Real.pi by ring, Real.cos_add_two_pi,
    Real.cos_pi_div_two]

-- Evaluate the two Fourier averages independently at their two sample angles.
example : (1 / 2 : ℝ) * ∑ j ∈ Icc (1 : ℕ) 2,
    Real.cos (Real.pi * ((1 : ℝ) - 0) * (1 + 2 * j) / 2) *
      (1 + 2 * Real.cos (Real.pi * (2 * j + 1) / 2)) ^ (1 : ℕ) = 0 := by
  rw [show Icc (1 : ℕ) 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)]
  norm_num [cos_three_halves, cos_five_halves]

private theorem oddAverage : (1 / 2 : ℝ) * ∑ j ∈ Icc (1 : ℕ) 2,
    Real.cos (Real.pi * ((1 : ℝ) - 1) * (1 + 2 * j) / 2) *
      (1 + 2 * Real.cos (Real.pi * (2 * j + 1) / 2)) ^ (1 : ℕ) = 1 := by
  rw [show Icc (1 : ℕ) 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)]
  norm_num [cos_three_halves, cos_five_halves]

example : (∑ k ∈ range (2 * 1 + 1), (trinomialCoefficient 1 (1 + 2 * k) : ℝ) * (-1) ^ k) = 1 := by
  rw [sum_trinomialCoefficient_arith_prog_alternating 1 1 2 (by decide) (by decide)]
  simpa only [Nat.cast_one, Nat.cast_ofNat] using oddAverage
