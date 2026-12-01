/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AssociationTests.MantelHaenszelFixedMargin
import Mathlib.Tactic.NormNum

/-!
# Tests for the single-table corrected chi-square

The table `(4, 2, 1, 3)` and its column swap both give `3/8`, testing opposite signs of
`A D - B C`. A balanced table gives `7/16`: the paper subtracts `1/2` before squaring,
without clipping the corrected deviation to zero.
-/

open WantedExt.Biology.StatisticalGenetics.MantelHaenszelWanted

namespace DomainsTest.Biology.StatisticalGenetics.AssociationTests.MantelHaenszelFixedMargin

private theorem table_moments :
    expectedCount 4 2 1 3 = 3 ∧ countVariance 4 2 1 3 = 2 / 3 ∧
    expectedCount 2 4 3 1 = 3 ∧ countVariance 2 4 3 1 = 2 / 3 ∧
    expectedCount 2 2 2 2 = 2 ∧ countVariance 2 2 2 2 = 4 / 7 := by
  have expect (A B C D x : ℝ) (hT : A + B + C + D ≠ 0)
      (hx : (A + B) * (A + C) = x * (A + B + C + D)) : expectedCount A B C D = x :=
    mul_right_cancel₀ hT ((expectedCount_mul_total hT).trans hx)
  have variance (A B C D x : ℝ) (hT : 1 < A + B + C + D)
      (hN : (A + B + C + D) ^ 2 * (A + B + C + D - 1) ≠ 0)
      (hx : (A + B) * (C + D) * (A + C) * (B + D) =
        x * ((A + B + C + D) ^ 2 * (A + B + C + D - 1))) : countVariance A B C D = x :=
    mul_right_cancel₀ hN ((countVariance_mul_normalizer hT).trans hx)
  refine ⟨expect 4 2 1 3 3 ?_ ?_, variance 4 2 1 3 (2 / 3) ?_ ?_ ?_,
    expect 2 4 3 1 3 ?_ ?_, variance 2 4 3 1 (2 / 3) ?_ ?_ ?_,
    expect 2 2 2 2 2 ?_ ?_, variance 2 2 2 2 (4 / 7) ?_ ?_ ?_⟩ <;> norm_num

example : (|4 - expectedCount 4 2 1 3| - 1 / 2) ^ 2 / countVariance 4 2 1 3 = 3 / 8 ∧
    ((|(4 : ℝ) * 3 - 2 * 1| - 10 / 2) ^ 2 * (10 - 1)) / (6 * 4 * 5 * 5) = 3 / 8 := by
  constructor
  · rw [table_moments.1, table_moments.2.1]
    norm_num
  · norm_num

example : (|2 - expectedCount 2 4 3 1| - 1 / 2) ^ 2 / countVariance 2 4 3 1 = 3 / 8 ∧
    ((|(2 : ℝ) * 1 - 4 * 3| - 10 / 2) ^ 2 * (10 - 1)) / (6 * 4 * 5 * 5) = 3 / 8 := by
  constructor
  · rw [table_moments.2.2.1, table_moments.2.2.2.1]
    norm_num
  · norm_num

example : (|2 - expectedCount 2 2 2 2| - 1 / 2) ^ 2 / countVariance 2 2 2 2 = 7 / 16 ∧
    ((|(2 : ℝ) * 2 - 2 * 2| - 8 / 2) ^ 2 * (8 - 1)) / (4 * 4 * 4 * 4) = 7 / 16 := by
  constructor
  · rw [table_moments.2.2.2.2.1, table_moments.2.2.2.2.2]
    norm_num
  · norm_num

example : (|4 - expectedCount 4 2 1 3| - 1 / 2) ^ 2 / countVariance 4 2 1 3 = 3 / 8 := by
  rw [correctedChiSquare_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end DomainsTest.Biology.StatisticalGenetics.AssociationTests.MantelHaenszelFixedMargin
