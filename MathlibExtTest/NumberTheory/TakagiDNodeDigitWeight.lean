/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TakagiDNodeDigitWeight

open MetaMathlibExt

namespace MathlibExtTest.NumberTheory.TakagiDNodeDigitWeight

-- `5 = 101₂` has `δ(5) = δ(2) + δ(3) + 1 = 2`, and the digit-weight sum has the single term
-- `2⁰ * 1 * (2 - 0 - 2 * (1 + 0 + 1) + 4) = 2`.
example : dcDNodes 5 = 2 := dcDNodes_small.2.2.2.1

example : (dcDNodes 5 : ℤ) = ∑ i ∈ Finset.range (Nat.log 2 5),
    2 ^ i * ((5 / 2 ^ i % 2 : ℕ) : ℤ) *
      ((Nat.log 2 5 : ℤ) - i - 2 * ∑ j ∈ Finset.Icc i (Nat.log 2 5), ((5 / 2 ^ j % 2 : ℕ) : ℤ) + 4) :=
  (dcDNodes_eq_sum_digit_weight 5 (by decide)).1

example : (dcDNodes 5 : ℤ) = ∑ i ∈ Finset.range (Nat.log 2 5),
    2 ^ i * ((5 / 2 ^ i % 2 : ℕ) : ℤ) *
      ((Nat.log 2 5 : ℤ) - i - 2 * (Nat.digits 2 (5 / 2 ^ i)).sum + 4) :=
  (dcDNodes_eq_sum_digit_weight 5 (by decide)).2

end MathlibExtTest.NumberTheory.TakagiDNodeDigitWeight
