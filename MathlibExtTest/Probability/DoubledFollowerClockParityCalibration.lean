/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DoubledFollowerClockParityCalibration
import Mathlib.Tactic

/-! # Parity readings with a duplicated follower clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, repetition of independent decisions, pp. 22–23. Vadhan discusses repeating independent trials. The parity of the first failed parallel tick and the private detectors are introduced here. -/

namespace DoubledFollowerClockParityCalibrationTest
open MathlibExt.Probability.DoubledFollowerClockParityCalibration

example : oddRead 1 2 (1/2) (1/2) 1=13/5 ∧ oddRead 1 2 (1/2) (1/2) 2=25/9 := by
  norm_num [oddRead]

end DoubledFollowerClockParityCalibrationTest
