/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.NegativeBaseHappyNumbersIsNegBaseHappyConsecutiveRunsSmall

/-!
# Tests for consecutive happy numbers in four negative bases

Derives four consecutive happy integers in each of the bases `-4`, `-6`, `-8`, and `-10`.

Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The Fibonacci
Quarterly 62 (2024), no. 2, 125–129.
-/

namespace MathlibExtTest.NumberTheory.Digits.NegativeBaseHappyNumbersIsNegBaseHappyConsecutiveRunsSmall

open MetaMathlibExt

private theorem four_happy (b : ℤ) (hb : b = -4 ∨ b = -6 ∨ b = -8 ∨ b = -10) :
    ∃ n : ℤ, IsNegBaseHappy b n ∧ IsNegBaseHappy b (n + 1) ∧
      IsNegBaseHappy b (n + 2) ∧ IsNegBaseHappy b (n + 3) := by
  obtain ⟨n, h⟩ := isNegBaseHappy_consecutive_runs_small b hb 4
  refine ⟨n, ?_, h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩
  simpa only [Nat.cast_zero, add_zero] using h 0 (by decide)

example : ∃ n : ℤ, IsNegBaseHappy (-4) n ∧ IsNegBaseHappy (-4) (n + 1) ∧
    IsNegBaseHappy (-4) (n + 2) ∧ IsNegBaseHappy (-4) (n + 3) :=
  four_happy (-4) (by decide)

example : ∃ n : ℤ, IsNegBaseHappy (-6) n ∧ IsNegBaseHappy (-6) (n + 1) ∧
    IsNegBaseHappy (-6) (n + 2) ∧ IsNegBaseHappy (-6) (n + 3) :=
  four_happy (-6) (by decide)

example : ∃ n : ℤ, IsNegBaseHappy (-8) n ∧ IsNegBaseHappy (-8) (n + 1) ∧
    IsNegBaseHappy (-8) (n + 2) ∧ IsNegBaseHappy (-8) (n + 3) :=
  four_happy (-8) (by decide)

example : ∃ n : ℤ, IsNegBaseHappy (-10) n ∧ IsNegBaseHappy (-10) (n + 1) ∧
    IsNegBaseHappy (-10) (n + 2) ∧ IsNegBaseHappy (-10) (n + 3) :=
  four_happy (-10) (by decide)

end MathlibExtTest.NumberTheory.Digits.NegativeBaseHappyNumbersIsNegBaseHappyConsecutiveRunsSmall
