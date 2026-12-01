/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DegenerateHarmonicRankStirlingFirst
import MathlibExt.Combinatorics.Enumerative.DegenerateStirlingFirstValues
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt

open Finset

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

-- At λ = α = n = 2, independently compute both sums, including the negative k = 2, i = 1 term.
example :
    (∑ k ∈ Icc 1 2, generalizedFallingFactorial (1 : ℝ) 2 k / k.factorial *
      degenerateHarmonicRank 2 2 2 (k - 1)) = 1 / 4 ∧
    (∑ k ∈ Icc 1 2, ∑ i ∈ Icc 1 k,
      (-1 : ℝ) ^ (k + i) * generalizedFallingFactorial 1 2 i * degenerateStirlingFirst 2 k i /
        ((2 : ℝ) ^ k * k.factorial)) = 1 / 4 := by
  have hI₁ : Icc (1 : ℕ) 1 = {1} := by decide
  have hI₂ : Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hS : degenerateStirlingFirst 2 2 1 = 1 := by
    rw [degenerateStirlingFirst_one_right _ (by decide : 0 < 2), choose_two_two]
    norm_num
  constructor <;>
    norm_num [hI₁, hI₂, rank_values.1, rank_values.2, hS, generalizedFallingFactorial_eq_prod_range,
      Finset.prod_range_succ, degenerateStirlingFirst_self (by norm_num : (2 : ℝ) ≠ 0)]

-- Apply the public theorem at a genuinely two-rank instance.
example :
    ∑ k ∈ Icc 1 2, generalizedFallingFactorial (1 : ℝ) 2 k / k.factorial *
      degenerateHarmonicRank 2 2 2 (k - 1) =
    ∑ k ∈ Icc 1 2, ∑ i ∈ Icc 1 k,
      (-1 : ℝ) ^ (k + i) * generalizedFallingFactorial 1 2 i * degenerateStirlingFirst 2 k i /
        ((2 : ℝ) ^ k * k.factorial) :=
  degenerateHarmonicRank_exp_sum_eq_stirlingFirst (by norm_num) (by norm_num) (by decide)

end MetaMathlibExt
