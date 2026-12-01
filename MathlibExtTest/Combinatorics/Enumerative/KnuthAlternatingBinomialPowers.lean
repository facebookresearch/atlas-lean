/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KnuthAlternatingBinomialPowers
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

-- The even branch includes the zeroth binomial coefficient.
example :
    (∑ k ∈ range (2 + 1), (-1 : ℚ) ^ k * (Nat.choose 2 k : ℚ) * 2 ^ (k + 3) /
      ((k : ℚ) + ((3 : ℕ) : ℚ) + 1)) = 14 / 15 := by
  rw [sum_neg_one_pow_choose_two_pow_div_add_one 3 2, ite_eq_left (show Even (2 : ℕ) by decide)]
  norm_num [sum_range_succ, Nat.choose]

-- The odd branch includes both odd indices of row three.
example :
    (∑ k ∈ range (1 + 1), (-1 : ℚ) ^ k * (Nat.choose 1 k : ℚ) * 2 ^ (k + 3) /
      ((k : ℚ) + ((3 : ℕ) : ℚ) + 1)) = -(6 / 5) := by
  rw [sum_neg_one_pow_choose_two_pow_div_add_one 3 1, ite_eq_right (show ¬Even (1 : ℕ) by decide),
    show Icc (1 : ℕ) ((3 + 1) / 2) = {1, 2} by decide]
  norm_num [sum_insert, Nat.choose]

-- The odd-index interval is empty at degree zero.
example :
    (∑ k ∈ range (1 + 1), (-1 : ℚ) ^ k * (Nat.choose 1 k : ℚ) * 2 ^ (k + 0) /
      ((k : ℚ) + ((0 : ℕ) : ℚ) + 1)) = 0 := by
  rw [sum_neg_one_pow_choose_two_pow_div_add_one 0 1, ite_eq_right (show ¬Even (1 : ℕ) by decide),
    show Icc (1 : ℕ) ((0 + 1) / 2) = ∅ by decide, sum_empty, neg_zero]
