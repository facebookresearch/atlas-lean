/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SketchRescalingEnergyCalibration
import Mathlib.Tactic

/-! # Energy concentration under two coordinate rescalings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, signed counters, p. 76. Vadhan uses sign counters for a frequency moment. Calibration from rescaled energy-concentration readings is proved here. -/

namespace SketchRescalingEnergyCalibrationTest
open MathlibExt.Probability.SketchRescalingEnergyCalibration
example : probe (1/2) (1/2) 1 = 5/9 := by norm_num [probe]
end SketchRescalingEnergyCalibrationTest
