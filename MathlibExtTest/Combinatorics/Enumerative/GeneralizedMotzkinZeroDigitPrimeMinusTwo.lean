/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinZeroDigitPrimeMinusTwo
import Mathlib.Tactic.IntervalCases

/-! # Checks for the last digits p − 2 and p − 1 in the Motzkin zero criterion -/

namespace MetaMathlibExt

private theorem trinom_values :
    centralTrinomial 1 1 0 = 1 ∧ centralTrinomial 1 1 1 = 1 ∧
      centralTrinomial 1 1 2 = 3 ∧ centralTrinomial 1 1 3 = 7 ∧ centralTrinomial 1 1 4 = 19 := by
  have h := centralTrinomial_one_one_values
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide] at h
  simpa only [List.map_cons, List.map_nil, List.cons.injEq, and_true] using h

-- With q = m = k = 0 and p = 5, M₃ = 4 and the two trinomial sides are 1 and 19.
example :
    generalizedMotzkin 1 1 3 ≡ 0 [ZMOD 5] ↔
      1 * centralTrinomial 1 1 0 ≡
        centralTrinomial 1 1 4 ^ 1 * centralTrinomial 1 1 1 [ZMOD 5] := by
  have hM : generalizedMotzkin 1 1 3 = 4 := by
    have h := generalizedMotzkin_one_one_values
    rw [show List.range 5 = [0, 1, 2, 3, 4] by decide] at h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    exact h.2.2.2.1
  obtain ⟨h₀, h₁, _, _, h₄⟩ := trinom_values
  rw [hM, h₀, h₁, h₄]
  decide

example :
    generalizedMotzkin 1 1 3 ≡ 0 [ZMOD 5] ↔
      1 * centralTrinomial 1 1 0 ≡
        centralTrinomial 1 1 4 ^ 1 * centralTrinomial 1 1 1 [ZMOD 5] := by
  apply generalizedMotzkin_zero_digit_prime_minus_two 1 1 5 0 0 0 3
    (by decide) (by decide) (by decide) (by decide) _ (by decide) (by decide)
  intro r hr
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := trinom_values
  interval_cases r <;> simp only [h₀, h₁, h₂, h₃, h₄] <;> decide

-- For p = 5 and n = 4 (q = m = k = 0), neither side holds: M₄ = 9,
-- and the reflected digit is 3, giving T₃ = 7 and T₄² = 361.
example :
    generalizedMotzkin 1 1 4 ≡ 0 [ZMOD 5] ↔
      1 * centralTrinomial 1 1 3 ≡
        centralTrinomial 1 1 4 ^ 1 * centralTrinomial 1 1 4 [ZMOD 5] := by
  have h := congrArg (fun L : List ℤ => L[4]?) generalizedMotzkin_one_one_values
  have hM : generalizedMotzkin 1 1 4 = 9 := by
    rw [show List.range 5 = [0, 1, 2, 3, 4] by decide] at h
    simpa using h
  obtain ⟨_, _, _, h₃, h₄⟩ := trinom_values
  rw [hM, h₃, h₄]
  decide

-- For n = 9 (q = k = 0, m = 1), the digit product gives residues represented
-- by 19, 3 and 3 for T₉, T₁₀ and T₁₁. Thus 2M₉ is congruent to 60.
example :
    generalizedMotzkin 1 1 9 ≡ 0 [ZMOD 5] ↔
      1 * centralTrinomial 1 1 2 ≡
        centralTrinomial 1 1 4 ^ 1 * centralTrinomial 1 1 3 [ZMOD 5] := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := trinom_values
  have h₉ := (constantTerm_linearLaurent_pow_digits 1 1 1 1 1 5 9 (by decide)).2
  have h₁₀ := (constantTerm_linearLaurent_pow_digits 1 1 1 1 1 5 10 (by decide)).2
  have h₁₁ := (constantTerm_linearLaurent_pow_digits 1 1 1 1 1 5 11 (by decide)).2
  rw [show Nat.digits 5 9 = [4, 1] by decide] at h₉
  rw [show Nat.digits 5 10 = [0, 2] by decide] at h₁₀
  rw [show Nat.digits 5 11 = [1, 2] by decide] at h₁₁
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    h₀, h₁, h₂, h₄, mul_one, one_mul] at h₉ h₁₀ h₁₁
  have h := (((h₉.mul_left (4 * 1 ^ 2 - 1 ^ 2)).add (h₁₀.mul_left (2 * 1))).sub h₁₁)
  rw [← generalizedMotzkin_centralTrinomial_relation] at h
  have hM : 2 * generalizedMotzkin 1 1 9 ≡ 2 * 0 [ZMOD 5] := by
    simpa only [one_pow, mul_one, Nat.cast_ofNat] using h.trans (by decide)
  have hzero := Int.ModEq.cancel_left_div_gcd (by decide : 0 < (5 : ℤ)) hM
  exact iff_of_true hzero (by rw [h₂, h₃, h₄]; decide)

example :
    generalizedMotzkin 1 1 9 ≡ 0 [ZMOD 5] ↔
      1 * centralTrinomial 1 1 2 ≡
        centralTrinomial 1 1 4 ^ 1 * centralTrinomial 1 1 3 [ZMOD 5] := by
  apply generalizedMotzkin_zero_digit_prime_minus_one 1 1 5 0 1 0 9
    (by decide) (by decide) (by decide) (by decide) _ (by decide) (by decide)
  intro r hr
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := trinom_values
  interval_cases r <;> simp only [h₀, h₁, h₂, h₃, h₄] <;> decide

end MetaMathlibExt
