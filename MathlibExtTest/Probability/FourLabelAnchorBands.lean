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

Source: the positive four-label completion region after anonymizing unequal pairs is derived here. -/

namespace FourLabelAnchorBandsTest
open MathlibExt.Probability.FourLabelAnchorBands

example : fits (1/10) 2 3 4 ∧ ¬fits (1/4) 2 3 4 ∧ fits (2/5) 2 3 4 := by
  have h := fun t ↦ bands t 2 3 4 (by norm_num) (by norm_num) (by norm_num)
  rw [h,h,h]; norm_num

end FourLabelAnchorBandsTest
