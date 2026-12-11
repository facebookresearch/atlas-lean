/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.Digits.ReverseDivisorQuotientFour

open MathlibExt.NumberTheory.Digits.ReverseDivisorWanted

-- Both alternatives occur, and the opposite quotient is impossible in each case.
example : Nat.reverseDigits 10 2178 = 4 * 2178 :=
  (reverseDigits_eq_four_or_nine_mul 2178 ⟨by decide, 4, by decide, by decide⟩).resolve_right
    (by decide)

example : Nat.reverseDigits 10 1089 = 9 * 1089 :=
  (reverseDigits_eq_four_or_nine_mul 1089 ⟨by decide, 9, by decide, by decide⟩).resolve_left
    (by decide)

-- A palindrome has quotient one and is not a reverse divisor.
example : ¬ IsReverseDivisor 121 := by
  intro h
  have := reverseDigits_eq_four_or_nine_mul 121 h
  exact (by decide : ¬ (Nat.reverseDigits 10 121 = 4 * 121 ∨
    Nat.reverseDigits 10 121 = 9 * 121)) this

example : ¬ HasPropertyPStar 2178 :=
  not_hasPropertyPStar_of_quotient_four 2178 (by decide) (by decide)

-- The trailing zero of the multiple disappears when its digits are reversed.
example : Nat.reverseDigits 10 (5 * 2178) = 9801 ∧ ¬ 2178 ∣ 9801 := by decide

-- Zero satisfies the reversal equation and does have the property.
example : Nat.reverseDigits 10 0 = 4 * 0 ∧ HasPropertyPStar 0 := by
  refine ⟨by decide, fun m hm => ?_⟩
  rw [Nat.zero_dvd.mp hm]
  decide
