/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinZeroDigitPrimeMinusTwo
import Mathlib.Tactic.IntervalCases

/-! # Checks for the last digit p − 2 in the Motzkin zero criterion -/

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

end MetaMathlibExt
