/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DissenterTiltPolarityCalibration
import Mathlib.Tactic

/-! # Conditional dissent under a tilted three-vote panel

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, majority amplification, pp. 22–23. Vadhan aggregates repeated decisions by majority. The named dissenter channel, odds tilt and blind polarity calibration are derived here. -/

namespace DissenterTiltPolarityCalibrationTest
open MathlibExt.Probability.DissenterTiltPolarityCalibration

example : report (3/4) 1 2 1 2 = 0 ∧ report (3/4) 2 2 1 2 = -1/4 := by norm_num [report]

end DissenterTiltPolarityCalibrationTest
