/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DegenerateHarmonicRankStirlingFirst
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt

open Finset PowerSeries

private theorem choose_two_two : Ring.choose (2 : ℝ) 2 = 1 := by
  simpa using Ring.choose_natCast (R := ℝ) 2 2

private theorem harmonic_one : generalizedDegenerateHarmonic 2 2 1 = 1 / 2 := by
  rw [generalizedDegenerateHarmonic_succ 2 2 0, generalizedDegenerateHarmonic_zero]
  norm_num [Ring.choose_one_right]

-- The rank-zero value is 1/2 - 1/8. For rank one, the convolution contributes (1/2)^2.
private theorem rank_values :
    degenerateHarmonicRank 2 2 2 0 = 3 / 8 ∧ degenerateHarmonicRank 2 2 2 1 = 1 / 4 := by
  constructor
  · rw [degenerateHarmonicRank_zero_right, generalizedDegenerateHarmonic_succ 2 2 1]
    norm_num [harmonic_one, choose_two_two]
  · have h₁ := degenerateHarmonicRank_succ_partial_sum (lam := 2) (α := 2)
      (by norm_num) (by norm_num) 1 0
    have h₂ := degenerateHarmonicRank_succ_partial_sum (lam := 2) (α := 2)
      (by norm_num) (by norm_num) 2 0
    norm_num [sum_range_succ, degenerateHarmonicRank_zero_left, degenerateHarmonicRank_zero_right,
      generalizedDegenerateHarmonic_zero, harmonic_one] at h₁ h₂
    linarith

-- The existing alternating shifted sum recovers the first two weights from the rank values.
private theorem weight_one : generalizedFallingFactorial (1 : ℝ) 2 1 = 1 := by
  have h := degenerateHarmonicRank_shifted_exp_weighted_sum (lam := 2) (α := 2)
    (by norm_num) (by norm_num) 0
  norm_num [sum_range_succ, degenerateHarmonicRank_zero_right, harmonic_one] at h
  linarith

private theorem weight_two : generalizedFallingFactorial (1 : ℝ) 2 2 = -1 := by
  have h := degenerateHarmonicRank_shifted_exp_weighted_sum (lam := 2) (α := 2)
    (by norm_num) (by norm_num) 1
  norm_num [sum_range_succ, rank_values.1, rank_values.2, weight_one] at h
  linarith

-- Compute the rank sum independently, including the nonzero rank-one contribution.
private theorem rank_sum :
    (∑ k ∈ Icc 1 2, generalizedFallingFactorial (1 : ℝ) 2 k / k.factorial *
      degenerateHarmonicRank 2 2 2 (k - 1)) = 1 / 4 := by
  have hI : Icc (1 : ℕ) 2 = {1, 2} := by decide
  norm_num [hI, rank_values.1, rank_values.2, weight_one, weight_two]

private theorem stirling_one_one : degenerateStirlingFirst 2 1 1 = 1 := by
  simpa [coeff_mk, Ring.choose_one_right] using degenerateStirlingFirst_div_factorial 2 1 1

private theorem stirling_two_one : degenerateStirlingFirst 2 2 1 = 1 := by
  have h := degenerateStirlingFirst_div_factorial 2 2 1
  norm_num [coeff_mk, choose_two_two] at h
  linarith

private theorem stirling_two_two : degenerateStirlingFirst 2 2 2 = 1 := by
  let U : PowerSeries ℝ := mk fun m => if m = 0 then 0 else Ring.choose 2 m / 2
  have hcoeff : coeff 2 (U ^ 2) = 1 := by
    rw [pow_two, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [U, sum_range_succ, choose_two_two, Ring.choose_one_right]
  have h := degenerateStirlingFirst_div_factorial 2 2 2
  change degenerateStirlingFirst 2 2 2 / (2 : ℕ).factorial =
    coeff 2 (U ^ 2) / (2 : ℕ).factorial at h
  norm_num [hcoeff] at h
  linarith

-- Compute the three signed terms independently: 1/2 - 1/8 - 1/8.
example :
    (∑ k ∈ Icc 1 2, ∑ i ∈ Icc 1 k,
      (-1 : ℝ) ^ (k + i) * generalizedFallingFactorial 1 2 i * degenerateStirlingFirst 2 k i /
        ((2 : ℝ) ^ k * k.factorial)) = 1 / 4 := by
  have hI₁ : Icc (1 : ℕ) 1 = {1} := by decide
  have hI₂ : Icc (1 : ℕ) 2 = {1, 2} := by decide
  norm_num [hI₁, hI₂, weight_one, weight_two, stirling_one_one, stirling_two_one, stirling_two_two]

-- Apply the public theorem to obtain the Stirling sum at the same instance.
example :
    (∑ k ∈ Icc 1 2, ∑ i ∈ Icc 1 k,
      (-1 : ℝ) ^ (k + i) * generalizedFallingFactorial 1 2 i * degenerateStirlingFirst 2 k i /
        ((2 : ℝ) ^ k * k.factorial)) = 1 / 4 :=
  (degenerateHarmonicRank_exp_sum_eq_stirlingFirst (lam := 2) (α := 2) (n := 2)
    (by norm_num) (by norm_num) (by decide)).symm.trans rank_sum

end MetaMathlibExt
