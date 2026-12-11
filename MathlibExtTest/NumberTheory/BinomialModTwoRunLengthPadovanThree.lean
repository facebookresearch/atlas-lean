/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomialModTwoRunLengthPadovanThree

/-! # Tests for the shifted Padovan binomial parity sum -/

namespace MathlibExtTest.NumberTheory.BinomialModTwoRunLengthPadovanThree

open MetaMathlibExt

private def paritySum (n : ℕ) : ℤ :=
  ((∑ k ∈ Finset.range (n + 1), ((n + 7 * k).choose (3 * n + k) * n.choose k) % 2 : ℕ) : ℤ)

private theorem paritySum_eq (n : ℕ) :
    paritySum n = runLengthTransform (fun i => (shiftedPadovanSequence i : ℤ)) n :=
  runLengthTransform_choose_add_seven_mul_padovan_three n

-- The empty product is one. An isolated one, even after a zero digit, gives zero.
example : paritySum 0 = 1 := by rw [paritySum_eq, runLengthTransform_zero]
example : paritySum 2 = 0 := by rw [paritySum_eq]; decide

-- Two and three consecutive ones give P(2) and P(3), both one.
example : paritySum 3 = 1 := by rw [paritySum_eq]; decide
example : paritySum 7 = 1 := by rw [paritySum_eq]; decide

-- In 11111011111 the zero separates two runs of length five: P(5) * P(5) = 4.
example : paritySum 2015 = 4 := by rw [paritySum_eq]; decide

end MathlibExtTest.NumberTheory.BinomialModTwoRunLengthPadovanThree
