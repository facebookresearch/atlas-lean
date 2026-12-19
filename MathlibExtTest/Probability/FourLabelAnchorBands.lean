/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FourLabelAnchorBands
import Mathlib.Tactic

/-! # Separated anchor-diagonal bands for censored four-label sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent repetitions. The positive four-label completion region after anonymizing unequal pairs is local. -/

namespace FourLabelAnchorBandsTest
open MathlibExt.Probability.FourLabelAnchorBands

example : fits (1/10) 2 3 4 ∧ ¬fits (1/4) 2 3 4 ∧ fits (2/5) 2 3 4 := by
  have h := fun t ↦ bands t 2 3 4 (by norm_num) (by norm_num) (by norm_num)
  rw [h,h,h]; norm_num

end FourLabelAnchorBandsTest
