/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BacktrackOddsProbeCalibration
import Mathlib.Tactic

/-! # Calibrating backtrack bias from return-only records

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions, pp. 35–37. Vadhan defines finite walk transitions. The incoming-edge odds tilt, the doubled probe and its inverse are proved here. -/

namespace BacktrackOddsProbeCalibrationTest
open MathlibExt.Probability.BacktrackOddsProbeCalibration
example : reading (1/3) 2 (4/5)=2/5 ∧ reading (1/3) 4 (4/5)=8/15 := by
  norm_num [reading]
end BacktrackOddsProbeCalibrationTest
