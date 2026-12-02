/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.KnuthOldSumBinomialQuotients
import MathlibExt.Combinatorics.KnuthOldSumPowers
import Mathlib.Tactic.NormNum

namespace MathlibExt.Combinatorics.KnuthOldSumWanted

-- At n = 0 the sole term has unit weight and denominator for every j.
example (j : ℕ) :
    ((2 * j + 1).choose 0 : ℚ) * ∑ k ∈ Finset.range 1,
      ((Nat.choose 0 k : ℚ) / (2 * j + 1 + k).choose (2 * j + 1)) *
        knuthOldSumWeight (0 - k) * (-1 : ℚ) ^ k = 1 := by
  change ((0 + 2 * j + 1).choose 0 : ℚ) * ∑ k ∈ Finset.range (0 + 1),
    ((Nat.choose 0 k : ℚ) / (2 * j + 1 + k).choose (2 * j + 1)) *
      knuthOldSumWeight (0 - k) * (-1 : ℚ) ^ k = 1
  rw [← knuthOldSum_eq_mul_sum_div 0 j, knuthOldSum_eq_sum_pow]
  norm_num

-- At n = 2 and j = 1, the terms with k = 1 and k = 2 have denominators 4 and 10.
example :
    (10 : ℚ) * ∑ k ∈ Finset.range 3,
      ((Nat.choose 2 k : ℚ) / (3 + k).choose 3) *
        knuthOldSumWeight (2 - k) * (-1 : ℚ) ^ k = 86 := by
  calc
    _ = ∑ k ∈ Finset.range 3, (Nat.choose 5 (2 - k) : ℚ) *
        knuthOldSumWeight (2 - k) * (-1 : ℚ) ^ k := (knuthOldSum_eq_mul_sum_div 2 1).symm
    _ = 86 := by
      rw [knuthOldSum_eq_sum_pow 2 1]
      norm_num [Finset.sum_range_succ, Nat.choose]

end MathlibExt.Combinatorics.KnuthOldSumWanted

namespace MetaMathlibExt

open Finset

private theorem zero_one : Icc (0 : ℕ) 1 = range 2 := by decide

-- For the identity (1 + t)^1 = t^0 + t^1 at u = 2, v = 1, both sums are -1/3.
-- The right-hand constant term uses binom(4, 2), not binom(3, 2).
example :
    (-1 : ℂ) * (gammaBinom 3 1)⁻¹ = -1 / 3 ∧
      (4 : ℂ) / 2 * ∑ k ∈ range 2, (-1 : ℂ) ^ k * (gammaBinom (2 - k + 1 + 1) 2)⁻¹ =
        -1 / 3 := by
  have h₁ : gammaBinom 3 1 = 3 := by
    simpa [Nat.choose] using gammaBinom_natCast 3 1
  have h₂ : gammaBinom 4 2 = 6 := by
    simpa [Nat.choose] using gammaBinom_natCast 4 2
  have h₃ : gammaBinom 3 2 = 3 := by
    simpa [Nat.choose] using gammaBinom_natCast 3 2
  constructor
  · rw [h₁]; ring
  · norm_num [sum_range_succ, h₂, h₃]

-- The reciprocal is zero at the pole of the upper Gamma factor, even for a nonintegral lower
-- argument. This occurs in the transform, e.g. for the constant identity at u = v = -1/2.
example : (gammaBinom (-1) (-(1 / 2)))⁻¹ = 0 := by
  rw [inv_gammaBinom, show (-1 : ℂ) + 1 = 0 by ring, Complex.Gamma_zero, div_zero]

example :
    (-1 : ℂ) * (gammaBinom 3 1)⁻¹ =
      (4 : ℂ) / 2 * ∑ k ∈ range 2, (-1 : ℂ) ^ k * (gammaBinom (2 - k + 1 + 1) 2)⁻¹ := by
  have hP (t : ℂ) :
      ∑ k ∈ Icc (0 : ℕ) 0, (fun _ : ℕ => (1 : ℂ)) k * (1 + t) ^ ((fun _ : ℕ => 1) k) =
        ∑ k ∈ Icc (0 : ℕ) 1, (fun _ : ℕ => (1 : ℂ)) k * t ^ id k := by
    simp [zero_one, sum_range_succ]
  have h := sum_neg_one_pow_inv_gammaBinom_of_binomial_poly_identity 0 0 0 1
    (fun _ => 1) (fun _ => 1) (fun _ => 1) id hP 2 1
    (by norm_num) (by norm_num) (by
      intro k hk
      have hk' : k ≤ 1 := (mem_Icc.mp hk).2
      interval_cases k <;> norm_num)
  norm_num [zero_one] at h ⊢
  exact h

end MetaMathlibExt
