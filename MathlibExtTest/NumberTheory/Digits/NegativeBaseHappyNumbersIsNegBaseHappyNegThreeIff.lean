/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.NegativeBaseHappyNumbersIsNegBaseHappyNegThreeIff

/-!
# Tests for happy numbers in base `-3`

These tests apply the characterization to positive and negative odd and even integers,
and use the arithmetic progression conclusion.

Statements from Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The
Fibonacci Quarterly 62 (2024), no. 2, 125–129.
-/

namespace MathlibExtTest.NumberTheory.Digits.NegativeBaseHappyNumbersIsNegBaseHappyNegThreeIff

open MetaMathlibExt

example : IsNegBaseHappy (-3) 23 :=
  (isNegBaseHappy_neg_three_iff.2 23).mpr (by decide)

example : IsNegBaseHappy (-3) (-19) :=
  (isNegBaseHappy_neg_three_iff.2 (-19)).mpr (by decide)

example : ¬ IsNegBaseHappy (-3) 24 := by
  rw [isNegBaseHappy_neg_three_iff.2]
  decide

example : ¬ IsNegBaseHappy (-3) (-20) := by
  rw [isNegBaseHappy_neg_three_iff.2]
  decide

example : ∃ n : ℤ, IsNegBaseHappy (-3) (n + 2 * (37 : ℕ)) ∧
    IsNegBaseHappy (-3) (n + 2 * (38 : ℕ)) := by
  obtain ⟨n, hn⟩ := isNegBaseHappy_neg_three_iff.1
  exact ⟨n, hn 37, hn 38⟩

end MathlibExtTest.NumberTheory.Digits.NegativeBaseHappyNumbersIsNegBaseHappyNegThreeIff
