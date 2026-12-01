/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinZeroDigitBelowPrimeMinusTwo
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Checks for last digits below p − 2 in the Motzkin zero criterion -/

namespace MetaMathlibExt

-- The constant term in the fifth Motzkin polynomial is 1 + 10 + 10 = 21.
-- Using the public trinomial recurrence and the relation to M gives the same value.
example :
    generalizedMotzkin 1 1 5 ≡ 0 [ZMOD 5] ↔ generalizedMotzkin 1 1 0 ≡ 0 [ZMOD 5] := by
  have hrange : List.range 5 = [0, 1, 2, 3, 4] := by decide
  have ht := centralTrinomial_one_one_values
  rw [hrange] at ht
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ht
  obtain ⟨_, _, _, h₃, h₄⟩ := ht
  have h₅ : centralTrinomial 1 1 5 = 51 := by
    have h := centralTrinomial_recurrence 1 1 3
    norm_num at h
    omega
  have h₆ : centralTrinomial 1 1 6 = 141 := by
    have h := centralTrinomial_recurrence 1 1 4
    norm_num at h
    omega
  have h₇ : centralTrinomial 1 1 7 = 393 := by
    have h := centralTrinomial_recurrence 1 1 5
    norm_num at h
    omega
  have hm₅ : generalizedMotzkin 1 1 5 = 21 := by
    have h := generalizedMotzkin_centralTrinomial_relation 1 1 5
    norm_num at h
    omega
  have hm₀ : generalizedMotzkin 1 1 0 = 1 := by
    have h := generalizedMotzkin_one_one_values
    rw [hrange] at h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    exact h.1
  rw [hm₅, hm₀]
  decide

-- A client can apply the theorem when the base-5 prefix is nonempty.
example :
    generalizedMotzkin 1 1 5 ≡ 0 [ZMOD 5] ↔ generalizedMotzkin 1 1 0 ≡ 0 [ZMOD 5] := by
  apply generalizedMotzkin_zero_digit_below_prime_minus_two 1 1 5 1 0 5
    (by decide) (by decide) (by decide) _ (by decide) (by decide)
  intro r hr
  have ht := centralTrinomial_one_one_values
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide] at ht
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ht
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := ht
  interval_cases r <;> simp only [h₀, h₁, h₂, h₃, h₄] <;> decide

end MetaMathlibExt
