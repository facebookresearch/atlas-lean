/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPGeneralizedMotzkinDigitPrimeMinusOne

/-! # Checks for Motzkin numbers with last digit `p - 1` -/

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.GeneralizedMotzkinModPGeneralizedMotzkinDigitPrimeMinusOne

private theorem trinom_values :
    centralTrinomial 1 1 0 = 1 ∧ centralTrinomial 1 1 1 = 1 ∧
      centralTrinomial 1 1 2 = 3 ∧ centralTrinomial 1 1 3 = 7 ∧ centralTrinomial 1 1 4 = 19 := by
  have h := centralTrinomial_one_one_values
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide] at h
  simpa only [List.map_cons, List.map_nil, List.cons.injEq, and_true] using h

-- With q = m = k = 0 and p = 5, both sides evaluate to 2 modulo 5.
example : ((1 : ℤ) ^ 2 - 4 * (1 : ℤ) ^ 2) ^ ((5 - 1) / 2) *
      (2 * (1 : ℤ) ^ 2 * generalizedMotzkin 1 1 4) ≡
      ((1 : ℤ) ^ 2 - 4 * (1 : ℤ) ^ 2) ^ (0 + 1) * centralTrinomial 1 1 0 *
        (1 * centralTrinomial 1 1 3 -
          centralTrinomial 1 1 4 ^ (0 + 1) * centralTrinomial 1 1 4) [ZMOD 5] := by
  have hM4 : generalizedMotzkin 1 1 4 = 9 := by
    have h := generalizedMotzkin_one_one_values
    rw [show List.range 5 = [0, 1, 2, 3, 4] by decide] at h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    exact h.2.2.2.2
  obtain ⟨h₀, _, _, h₃, h₄⟩ := trinom_values
  rw [hM4, h₀, h₃, h₄]
  decide

-- The same instance, obtained from the theorem.
example : (let ℓ := 5 - 2 - 0;
    ((1 : ℤ) ^ 2 - 4 * (1 : ℤ) ^ 2) ^ ((5 - 1) / 2) *
      (2 * (1 : ℤ) ^ 2 * generalizedMotzkin 1 1 4) ≡
      ((1 : ℤ) ^ 2 - 4 * (1 : ℤ) ^ 2) ^ (0 + 1) * centralTrinomial 1 1 0 *
        (1 * centralTrinomial 1 1 ℓ -
          centralTrinomial 1 1 (5 - 1) ^ (0 + 1) * centralTrinomial 1 1 (ℓ + 1))
      [ZMOD 5]) := by
  exact generalizedMotzkin_digit_prime_minus_one 1 1 5 0 0 0 4
    (by decide) (by decide) (by decide) (by decide) (by decide)

-- A larger instance with q = 1, m = 2, k = 1 and n = 199.
example : (let ℓ := 5 - 2 - 2;
    ((1 : ℤ) ^ 2 - 4 * (1 : ℤ) ^ 2) ^ ((5 - 1) / 2) *
      (2 * (1 : ℤ) ^ 2 * generalizedMotzkin 1 1 199) ≡
      ((1 : ℤ) ^ 2 - 4 * (1 : ℤ) ^ 2) ^ (2 + 1) * centralTrinomial 1 1 1 *
        (1 * centralTrinomial 1 1 ℓ -
          centralTrinomial 1 1 (5 - 1) ^ (1 + 1) * centralTrinomial 1 1 (ℓ + 1))
      [ZMOD 5]) := by
  exact generalizedMotzkin_digit_prime_minus_one 1 1 5 1 2 1 199
    (by decide) (by decide) (by decide) (by decide) (by decide)

end MathlibExtTest.Combinatorics.Enumerative.GeneralizedMotzkinModPGeneralizedMotzkinDigitPrimeMinusOne
