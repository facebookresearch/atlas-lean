/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MajorityResetEnergyCalibration
import Mathlib.Tactic

/-! # Majority contrasts with a shared reset chance

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, majority amplification, pp. 22–23. Vadhan repeats a randomized decision and aggregates a majority. The named partial resets and their pooled calibration are derived here. -/

namespace MajorityResetEnergyCalibrationTest
open MathlibExt.Probability.MajorityResetEnergyCalibration

example : vote (1/2) 0 (-1/2)=0 ∧ vote (1/4) 0 (-1/2)= -1/8 := by norm_num [vote]

end MajorityResetEnergyCalibrationTest
