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

-- At the nontrivial index (n,k) = (3,1), the terms are 0, -1/2 and 1/3.
example :
    (∑ i ∈ Finset.Icc 1 3, (signedStirlingFirst 2 (i - 1) : ℚ) *
      (Nat.stirlingSecond i 1 : ℚ) / i) = -1 / 6 := by
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
  norm_num [signedStirlingFirst_apply, Nat.stirlingFirst, Nat.stirlingSecond]

example : (1 / (3 : ℚ)) * ((3 : ℕ).choose 1 : ℚ) * bernoulliSecond 2 = -1 / 6 := by
  rw [bernoulliSecond_eq_sum]
  norm_num [Finset.sum_range_succ, signedStirlingFirst_apply, Nat.stirlingFirst]

-- At the boundary n = k = 1, both sides are 1.
example :
    (∑ i ∈ Finset.Icc 1 1, (signedStirlingFirst 0 (i - 1) : ℚ) *
      (Nat.stirlingSecond i 1 : ℚ) / i) = 1 := by
  norm_num [Finset.Icc_self, signedStirlingFirst_self, Nat.stirlingSecond_self]

example : (1 / (1 : ℚ)) * ((1 : ℕ).choose 1 : ℚ) * bernoulliSecond 0 = 1 := by
  norm_num [bernoulliSecond_eq_sum, Finset.sum_range_succ, signedStirlingFirst_self]

example := sum_signed_stirlingSecond_div 3 1 (by decide) (by decide)
