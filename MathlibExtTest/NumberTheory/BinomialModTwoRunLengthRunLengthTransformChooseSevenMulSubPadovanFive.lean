/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomialModTwoRunLengthRunLengthTransformChooseSevenMulSubPadovanFive

/-!
# Tests for the shifted Padovan binomial parity sum

These examples distinguish the Padovan offset, a zero following a run, a longer run, and
multiplication across separated runs, including runs with different nontrivial weights.
-/

namespace MathlibExtTest.NumberTheory

namespace BinomialModTwoRunLengthRunLengthTransformChooseSevenMulSubPadovanFive

open MetaMathlibExt

example :
    ((∑ k ∈ Finset.range 8, ((7 * k - 7).choose (7 + k) *
      (7 : ℕ).choose k) % 2 : ℕ) : ℤ) = 2 := by
  rw [runLengthTransform_choose_seven_mul_sub_padovan_five 7]
  decide

example :
    ((∑ k ∈ Finset.range 15, ((7 * k - 14).choose (14 + k) *
      (14 : ℕ).choose k) % 2 : ℕ) : ℤ) = 2 := by
  rw [runLengthTransform_choose_seven_mul_sub_padovan_five 14]
  decide

example :
    ((∑ k ∈ Finset.range 32, ((7 * k - 31).choose (31 + k) *
      (31 : ℕ).choose k) % 2 : ℕ) : ℤ) = 3 := by
  rw [runLengthTransform_choose_seven_mul_sub_padovan_five 31]
  decide

example :
    ((∑ k ∈ Finset.range 120, ((7 * k - 119).choose (119 + k) *
      (119 : ℕ).choose k) % 2 : ℕ) : ℤ) = 4 := by
  rw [runLengthTransform_choose_seven_mul_sub_padovan_five 119]
  decide

example :
    ((∑ k ∈ Finset.range 480, ((7 * k - 479).choose (479 + k) *
      (479 : ℕ).choose k) % 2 : ℕ) : ℤ) = 6 := by
  rw [runLengthTransform_choose_seven_mul_sub_padovan_five 479]
  decide

end BinomialModTwoRunLengthRunLengthTransformChooseSevenMulSubPadovanFive

end MathlibExtTest.NumberTheory
