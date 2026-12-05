/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.BernoulliSecondKindStirlingSum
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BernoulliSecondKindWanted MetaMathlibExt

-- The constant term comes entirely from the term indexed by zero.
example : bernoulliSecond 0 = 1 := by
  rw [bernoulliSecond_eq_sum]
  simp

-- The two nonzero signed Stirling terms at n = 2 subtract rather than add.
example : bernoulliSecond 2 = -1 / 6 := by
  rw [bernoulliSecond_eq_sum]
  norm_num [Finset.sum_range_succ, signedStirlingFirst_succ_succ]

-- At r = 2 and n = 1 the signed Stirling row is (0, 1), so the reciprocal sum is 1/3.
example : (∑ k ∈ Finset.range (1 + 1), (signedStirlingFirst 1 k : ℚ) / (k + 2)) = 1 / 3 := by
  norm_num [Finset.sum_range_succ]

-- Both inner weights are 1: the Bernoulli side is B₁* + B₂* = 1/2 - 1/6 = 1/3.
example :
    (∑ k ∈ Finset.range 2,
      (∑ l ∈ Finset.range (2 - k), (Nat.choose (2 - 1) l : ℚ) *
        (Nat.stirlingSecond (2 - 1 - l) k : ℚ) * (1 : ℚ) ^ l) * bernoulliSecond (1 + k)) =
      1 / 3 := by
  norm_num [bernoulliSecond_eq_sum, Finset.sum_range_succ, signedStirlingFirst_succ_succ,
    Nat.choose_succ_succ, Nat.stirlingSecond_self]

example : (∑ k ∈ Finset.range (1 + 1), (signedStirlingFirst 1 k : ℚ) / (k + 2)) =
    ∑ k ∈ Finset.range 2,
      (∑ l ∈ Finset.range (2 - k), (Nat.choose (2 - 1) l : ℚ) *
        (Nat.stirlingSecond (2 - 1 - l) k : ℚ) * (1 : ℚ) ^ l) * bernoulliSecond (1 + k) :=
  sum_signed_div_add 2 1 (by decide)

-- At the nontrivial index (n,k) = (3,1), the terms are 0, -1/2 and 1/3.
example :
    (∑ i ∈ Finset.Icc 1 3, (signedStirlingFirst 2 (i - 1) : ℚ) *
      (Nat.stirlingSecond i 1 : ℚ) / i) = -1 / 6 := by
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
  norm_num [signedStirlingFirst_succ_succ, Nat.stirlingSecond]

example : (1 / (3 : ℚ)) * ((3 : ℕ).choose 1 : ℚ) * bernoulliSecond 2 = -1 / 6 := by
  rw [bernoulliSecond_eq_sum]
  norm_num [Finset.sum_range_succ, signedStirlingFirst_succ_succ]

-- At the boundary n = k = 1, both sides are 1.
example :
    (∑ i ∈ Finset.Icc 1 1, (signedStirlingFirst 0 (i - 1) : ℚ) *
      (Nat.stirlingSecond i 1 : ℚ) / i) = 1 := by
  norm_num [Finset.Icc_self, signedStirlingFirst_self, Nat.stirlingSecond_self]

example : (1 / (1 : ℚ)) * ((1 : ℕ).choose 1 : ℚ) * bernoulliSecond 0 = 1 := by
  norm_num [bernoulliSecond_eq_sum, Finset.sum_range_succ, signedStirlingFirst_self]

example := sum_signed_stirlingSecond_div 3 1 (by decide) (by decide)
