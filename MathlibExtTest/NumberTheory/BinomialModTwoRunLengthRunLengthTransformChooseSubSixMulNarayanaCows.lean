/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomialModTwoRunLengthRunLengthTransformChooseSubSixMulNarayanaCows

/-!
# Tests for the Narayana's cows binomial parity sum

These examples use `MetaMathlibExt.runLengthTransform_choose_sub_six_mul_narayanaCows`
on a length-three run, a run followed by a zero, and two separated length-three runs.
-/

namespace MathlibExtTest.NumberTheory

namespace BinomialModTwoRunLengthRunLengthTransformChooseSubSixMulNarayanaCows

open MetaMathlibExt

example :
    ((∑ k ∈ Finset.range 8, ((7 - k).choose (6 * k) * (7 : ℕ).choose k) % 2 : ℕ) : ℤ) = 2 := by
  rw [runLengthTransform_choose_sub_six_mul_narayanaCows 7]
  decide

example :
    ((∑ k ∈ Finset.range 15, ((14 - k).choose (6 * k) * (14 : ℕ).choose k) % 2 : ℕ) : ℤ) = 2 := by
  rw [runLengthTransform_choose_sub_six_mul_narayanaCows 14]
  decide

example :
    ((∑ k ∈ Finset.range 120,
      ((119 - k).choose (6 * k) * (119 : ℕ).choose k) % 2 : ℕ) : ℤ) = 4 := by
  rw [runLengthTransform_choose_sub_six_mul_narayanaCows 119]
  decide

end BinomialModTwoRunLengthRunLengthTransformChooseSubSixMulNarayanaCows

end MathlibExtTest.NumberTheory
