/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PalindromeCalibratedWalkArrow
import Mathlib.Tactic

/-! # One palindrome calibrates a noisy time arrow

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions, pp. 35–37. Vadhan propagates walks with a transition matrix. The common time-reversal reporting error and its calibration by one backtrack are proved here. -/

namespace PalindromeCalibratedWalkArrowTest
open MathlibExt.Probability.PalindromeCalibratedWalkArrow
example : arrow (fun i j : Bool ↦ if i && !j then 1/4 else 1/8) (1/4) true false =
    7/32 := by norm_num [arrow]
end PalindromeCalibratedWalkArrowTest
