/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.NegativeBaseHappyNumbersIsNegBaseHappyConsecutiveRunsEven

/-!
# Tests for consecutive happy numbers in even negative bases

Derives four consecutive happy integers in each of the bases `-14` and `-6` using
`MetaMathlibExt.isNegBaseHappy_consecutive_runs_even`.

Statements from Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The
Fibonacci Quarterly 62 (2024), no. 2, 125–129.
-/

namespace MathlibExtTest.NumberTheory.Digits
namespace NegativeBaseHappyNumbersIsNegBaseHappyConsecutiveRunsEven

open MetaMathlibExt

example : ∃ n : ℤ, IsNegBaseHappy (-14) n ∧ IsNegBaseHappy (-14) (n + 1) ∧
    IsNegBaseHappy (-14) (n + 2) ∧ IsNegBaseHappy (-14) (n + 3) := by
  obtain ⟨n, h⟩ := isNegBaseHappy_consecutive_runs_even (-14) (by decide) (by decide) 4
  refine ⟨n, ?_, h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩
  simpa only [Nat.cast_zero, add_zero] using h 0 (by decide)

example : ∃ n : ℤ, IsNegBaseHappy (-6) n ∧ IsNegBaseHappy (-6) (n + 1) ∧
    IsNegBaseHappy (-6) (n + 2) ∧ IsNegBaseHappy (-6) (n + 3) := by
  obtain ⟨n, h⟩ := isNegBaseHappy_consecutive_runs_even (-6) (by decide) (by decide) 4
  refine ⟨n, ?_, h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩
  simpa only [Nat.cast_zero, add_zero] using h 0 (by decide)

end NegativeBaseHappyNumbersIsNegBaseHappyConsecutiveRunsEven
end MathlibExtTest.NumberTheory.Digits
