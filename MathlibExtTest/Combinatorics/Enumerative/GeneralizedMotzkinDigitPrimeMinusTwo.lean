/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinDigitPrimeMinusTwo
import Mathlib.Tactic.NormNum

/-! # Tests for the generalized Motzkin congruence at last digit p − 2 -/

open MetaMathlibExt

-- At p = 3, the shift by two takes 121₃ to 200₃. The carried term is the only
-- contribution when b = 0 and m = 1, and gives the nonzero residue −T₂ = 1 modulo 3.
example : (2 : ℤ) * generalizedMotzkin 1 0 16 ≡ 1 [ZMOD 3] := by
  have h₂ : centralTrinomial 1 0 2 = 2 := by
    have h := centralTrinomial_recurrence 1 0 0
    norm_num [centralTrinomial_zero, centralTrinomial_one] at h
    omega
  have h := generalizedMotzkin_digit_prime_minus_two 1 0 3 0 1 1 16
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h' : (2 : ℤ) * generalizedMotzkin 1 0 16 ≡ -2 [ZMOD 3] := by
    simpa [centralTrinomial_zero, h₂] using h
  exact h'.trans (by decide)

-- At p = 5, both the noncarrying and carrying terms contribute; the leading digit is 2.
example : (2 : ℤ) * generalizedMotzkin 1 1 298 ≡ 4 [ZMOD 5] := by
  have h₂ : centralTrinomial 1 1 2 = 3 :=
    congrArg (fun values : List ℤ => values[2]!) centralTrinomial_one_one_values
  have h₄ : centralTrinomial 1 1 4 = 19 :=
    congrArg (fun values : List ℤ => values[4]!) centralTrinomial_one_one_values
  have h := generalizedMotzkin_digit_prime_minus_two 1 1 5 2 1 1 298
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [centralTrinomial_one, h₂, h₄] at h
  exact h.trans (by decide)

-- The public statement remains usable with both a = 0 and an empty run of p − 1 digits.
example : (2 : ℤ) * 0 ^ 2 * generalizedMotzkin 0 1 1 ≡
    centralTrinomial 0 1 0 * (1 * centralTrinomial 0 1 0 * centralTrinomial 0 1 2 ^ 1 -
      centralTrinomial 0 1 1) [ZMOD 3] := by
  exact generalizedMotzkin_digit_prime_minus_two 0 1 3 0 0 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
