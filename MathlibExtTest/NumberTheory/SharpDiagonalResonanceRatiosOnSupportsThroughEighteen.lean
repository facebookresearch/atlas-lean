/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SharpDiagonalResonanceRatiosOnSupportsThroughEighteen

import Mathlib

open MetaMathlibExt

/-- The size-four maximizer `{1, 2, 4, 8}` attains the top value `26 / 15`. -/
example : (∑ n ∈ ({1, 2, 4, 8} : Finset ℕ),
      ((({1, 2, 4, 8} : Finset ℕ).filter (· ∣ n)).card : ℚ) / n) /
      ∑ n ∈ ({1, 2, 4, 8} : Finset ℕ), (1 : ℚ) / n = 26 / 15 := by
  have h := sharp_diagonal_resonance_ratios_on_supports_through_eighteen.2 0 {1, 2, 4, 8}
    (by decide) (by decide)
  split_ifs at h with h1
  all_goals first | exact h | (exfalso; revert h1; decide)

/-- The size-four runner-up `{1, 2, 4, 6}` attains the next value `39 / 23`. -/
example : (∑ n ∈ ({1, 2, 4, 6} : Finset ℕ),
      ((({1, 2, 4, 6} : Finset ℕ).filter (· ∣ n)).card : ℚ) / n) /
      ∑ n ∈ ({1, 2, 4, 6} : Finset ℕ), (1 : ℚ) / n = 39 / 23 := by
  have h := sharp_diagonal_resonance_ratios_on_supports_through_eighteen.2 0 {1, 2, 4, 6}
    (by decide) (by decide)
  split_ifs at h with h1 h2
  all_goals first | exact h | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)
