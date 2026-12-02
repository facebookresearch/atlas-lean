/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassas
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

-- On the 1×1 board there are no black squares; on the 2×2 board there are two,
-- and these share a diagonal. The 3×3 board has two legal pairs on black squares.
private theorem oneBoard_one : (bishopsBlack 1 1 : ℤ) = 0 := by
  rw [(bishopsBlack_recurrence 0 0).1, (bishopsBlack_recurrence 0 0).2.2,
    (bishopsBlack_recurrence 0 0).2.1]
  norm_num

private theorem twoBoard_one : (bishopsBlack 2 1 : ℤ) = 2 := by
  rw [(bishopsBlack_recurrence 1 0).1, oneBoard_one, (bishopsBlack_recurrence 1 0).2.1]
  norm_num

private theorem twoBoard_two : (bishopsBlack 2 2 : ℤ) = 0 := by
  have h : (bishopsBlack 1 2 : ℤ) = 0 := by
    rw [(bishopsBlack_recurrence 0 1).1, (bishopsBlack_recurrence 0 1).2.2,
      (bishopsBlack_recurrence 0 0).2.2]
    norm_num
  rw [(bishopsBlack_recurrence 1 1).1, h, oneBoard_one]
  norm_num

example : (bishopsBlack 3 2 : ℤ) = 2 := by
  rw [(bishopsBlack_recurrence 2 1).1, twoBoard_two, twoBoard_one]
  norm_num

-- Independently compute the sum at (3, 2): only j = 0 and j = 1 contribute,
-- with S(3, 1) = S(2, 1) = 1.
private theorem threeBoard_sum :
    (∑ j ∈ range (2 + 1), (3 / 2 : ℕ).choose j * extStirlingSecond (3 - (j : ℤ)) (3 - 2)) = 2 := by
  have h₀ : extStirlingSecond 3 1 = 1 :=
    (extStirlingSecond_natCast 3 1).trans (Nat.stirlingSecond_one_right 2)
  have h₁ : extStirlingSecond 2 1 = 1 :=
    (extStirlingSecond_natCast 2 1).trans (Nat.stirlingSecond_one_right 1)
  norm_num [sum_range_succ, Nat.choose, h₀, h₁]

example : bishopsBlack 3 2 = 2 :=
  (bishopsBlack_eq_sum 3 2).trans threeBoard_sum
