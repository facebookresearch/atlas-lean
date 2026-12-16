/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SeventySevenEighteenthsFourPadicDigitStreams

open MetaMathlibExt PadicInt

example : ∃ a : ℤ_[3], 2 * a = 7 ∧ a.padicDigit 2 = 1 ∧ a.padicDigit 3 = 1 := by
  obtain ⟨a,A,D⟩ := seventy_seven_eighteenths_four_padic_digit_streams.2.1
  exact ⟨a,A,D 2,D 3⟩
