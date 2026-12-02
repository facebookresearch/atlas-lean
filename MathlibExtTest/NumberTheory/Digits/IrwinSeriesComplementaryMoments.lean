/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.IrwinSeriesComplementaryMoments
import Mathlib.Tactic.NormNum

/-!
# Tests for the complementary-moment series of Irwin prefix sums

The examples exercise the smallest positive prefix and a case with an extra
occurrence of the selected digit beyond the prefix.
-/

namespace MetaMathlibExt

example : leadingIrwinSum 2 0 0 1 =
    ∑' m : ℕ, complementaryMoment 2 0 0 m (by decide) / (2 : ℝ) ^ (m + 1) := by
  obtain ⟨S, hTerms, hMoments, _, _⟩ :=
    leadingReciprocal_hasSum_complementaryMoments 2 0 (by decide) (by decide) 0 1
      (by decide) (by decide)
  rw [leadingIrwinSum, hTerms.tsum_eq]
  simpa only [show digitCount 2 0 1 = 0 by decide, Nat.sub_zero,
    show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num] using hMoments.tsum_eq.symm

example : 0 < complementaryMoment 2 1 1 3 (by decide) / (3 : ℝ) ^ (3 + 1 : ℕ) := by
  obtain ⟨_, _, _, hPositive, _⟩ :=
    leadingReciprocal_hasSum_complementaryMoments 2 1 (by decide) (by decide) 2 2
      (by decide) (by decide)
  simpa only [show digitCount 2 1 2 = 1 by decide, show (2 : ℕ) - 1 = 1 by decide,
    show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] using hPositive 3

end MetaMathlibExt
