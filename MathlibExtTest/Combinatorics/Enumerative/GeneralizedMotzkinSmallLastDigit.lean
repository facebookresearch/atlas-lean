/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModP
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinSmallLastDigit

/-! # Tests for the small-last-digit generalized Motzkin congruence -/

open MetaMathlibExt

-- At p = 5, the indices 12, 13, 14 have digits 22, 23, 24, respectively.
-- Their trinomial digit products are 9, 21, 57, so 2*M₁₂ ≡ 3*9 + 2*21 - 57 ≡ 2.
example : 2 * generalizedMotzkin 1 1 12 ≡ 2 [ZMOD 5] := by
  have h₂ : centralTrinomial 1 1 2 = 3 :=
    congrArg (fun values : List ℤ => values[2]!) centralTrinomial_one_one_values
  have h₃ : centralTrinomial 1 1 3 = 7 :=
    congrArg (fun values : List ℤ => values[3]!) centralTrinomial_one_one_values
  have h₄ : centralTrinomial 1 1 4 = 19 :=
    congrArg (fun values : List ℤ => values[4]!) centralTrinomial_one_one_values
  have h12 := (constantTerm_linearLaurent_pow_digits 1 1 1 1 1 5 12 (by decide)).2
  have h13 := (constantTerm_linearLaurent_pow_digits 1 1 1 1 1 5 13 (by decide)).2
  have h14 := (constantTerm_linearLaurent_pow_digits 1 1 1 1 1 5 14 (by decide)).2
  rw [show Nat.digits 5 12 = [2, 2] by decide] at h12
  rw [show Nat.digits 5 13 = [3, 2] by decide] at h13
  rw [show Nat.digits 5 14 = [4, 2] by decide] at h14
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h₂, h₃, h₄,
    mul_one] at h12 h13 h14
  have h := ((h12.mul_left 3).add (h13.mul_left 2)).sub h14
  rw [show (2 : ℤ) = 2 * 1 ^ 2 by decide, generalizedMotzkin_centralTrinomial_relation]
  exact h.trans (by decide)

-- Client: 12 has last digit 2 = p - 3, and its nonzero prefix contributes T₂ = 3.
example : 2 * generalizedMotzkin 1 1 12 ≡ 2 [ZMOD 5] := by
  have hT : centralTrinomial 1 1 2 = 3 :=
    congrArg (fun values : List ℤ => values[2]!) centralTrinomial_one_one_values
  have hM : generalizedMotzkin 1 1 2 = 2 :=
    congrArg (fun values : List ℤ => values[2]!) generalizedMotzkin_one_one_values
  have h := generalizedMotzkin_digit_below_prime_minus_two 1 1 5 2 2 12
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hT, hM] at h
  exact h.trans (by decide)

-- Client: the empty prefix and zero exponent require no extra nonzero hypothesis.
example : 2 * generalizedMotzkin 1 1 0 ≡ 2 [ZMOD 5] := by
  have hT : centralTrinomial 1 1 0 = 1 :=
    congrArg (fun values : List ℤ => values[0]!) centralTrinomial_one_one_values
  have hM : generalizedMotzkin 1 1 0 = 1 :=
    congrArg (fun values : List ℤ => values[0]!) generalizedMotzkin_one_one_values
  have h := generalizedMotzkin_digit_below_prime_minus_two 1 1 5 0 0 0
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hT] at h
  nth_rw 2 [hM] at h
  exact h
