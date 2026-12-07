/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.BernoulliStirlingSum

open MathlibExt.NumberTheory.BernoulliSecondKindWanted

-- At degree zero the empty partition contributes one.
example : bernoulli 0 = 1 := by
  rw [bernoulli_eq_sum_stirlingSecond]
  norm_num [Nat.stirlingSecond]

-- Degree one distinguishes the two Bernoulli sign conventions.
example : bernoulli 1 = -1 / 2 := by
  rw [bernoulli_eq_sum_stirlingSecond]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial]

-- The two nonzero terms in degree two have opposite signs.
example : bernoulli 2 = 1 / 6 := by
  rw [bernoulli_eq_sum_stirlingSecond]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial]

open MetaMathlibExt in
-- The two summands are 1 and -1/2, using the signed first-kind convention.
example : (∑ i ∈ Finset.Icc 1 2,
    (Nat.stirlingSecond 2 i : ℚ) * (signedStirlingFirst i 1 : ℚ) / i) = 1 / 2 := by
  have h : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [h]
  norm_num [Finset.sum_insert, signedStirlingFirst_apply, Nat.stirlingFirst, Nat.stirlingSecond]

-- This is the nonzero delta case; the Bernoulli contribution alone is -1/2.
example : (1 / (2 : ℚ)) * (Nat.choose 2 1 : ℚ) * bernoulli (2 - 1) +
    (if (2 : ℕ) - 1 = 1 then 1 else 0) = 1 / 2 := by
  norm_num [Nat.choose, bernoulli_one]

open MetaMathlibExt in
-- At k = n the delta is zero and only the diagonal summand survives.
example : (∑ i ∈ Finset.Icc 2 2,
    (Nat.stirlingSecond 2 i : ℚ) * (signedStirlingFirst i 2 : ℚ) / i) = 1 / 2 := by
  simp [Finset.Icc_self, Nat.stirlingSecond_self, signedStirlingFirst_self]

example : (1 / (2 : ℚ)) * (Nat.choose 2 2 : ℚ) * bernoulli (2 - 2) +
    (if (2 : ℕ) - 1 = 2 then 1 else 0) = 1 / 2 := by
  norm_num

open MetaMathlibExt in
example : (∑ i ∈ Finset.Icc 1 2,
    (Nat.stirlingSecond 2 i : ℚ) * (signedStirlingFirst i 1 : ℚ) / i) =
      (1 / (2 : ℚ)) * (Nat.choose 2 1 : ℚ) * bernoulli (2 - 1) +
        (if (2 : ℕ) - 1 = 1 then 1 else 0) :=
  sum_stirlingSecond_signed_div_delta 2 1 (by decide) (by decide)
