/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.NegativePellEvenQuotientGcd

/-! # Tests for coprimality of negative Pell terms at indices with even quotient -/

namespace MathlibExtTest.NumberTheory.NegativePellEvenQuotientGcd

open MetaMathlibExt

-- Squaring `1 + √2` gives `3 + 2√2`, and squaring again gives `17 + 12√2`.
example : Int.gcd (negPellF 2 4) (negPellF 2 2) = 1 := by
  have h₂ := negPell_add 2 1 1
  norm_num [negPellF_two_one.1, negPellF_two_one.2] at h₂
  have h₄ := negPell_add 2 2 2
  norm_num [h₂.1, h₂.2] at h₄
  simpa only [h₄.1, h₂.1] using (show Int.gcd 17 3 = 1 by decide)

-- The statement does not require `d` to be square-free: `7² - 50 = -1`.
example : Int.gcd (negPellF 50 4) (negPellF 50 1) = 1 :=
  negPellF_gcd_of_even_quotient 50 (by decide) ⟨7, 1, by norm_num⟩ 4 1
    (by decide) (by decide) (by decide) ⟨2, by decide⟩

end MathlibExtTest.NumberTheory.NegativePellEvenQuotientGcd
