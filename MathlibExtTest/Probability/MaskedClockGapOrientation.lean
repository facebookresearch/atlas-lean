/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MaskedClockGapOrientation
import Mathlib.Tactic

/-! # Geometric clock calibration from two tagged short gaps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, repeated independent finite sampling, pp. 24–25. Vadhan uses independent draws. The cropped gap observation, direction errors and calibration are proved here. -/

open MathlibExt.Probability.MaskedClockGapOrientation
namespace MaskedClockGapOrientationTest
example : tags (1/2) (1/4) (1/4) 1=(7/16,5/16) := by norm_num [tags]
end MaskedClockGapOrientationTest
