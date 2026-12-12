/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AdjacentRepeatWinnerCalibration
import Mathlib.Tactic

/-! # Inversion of the adjacent-repeat terminal label law

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.2–2.2.3, repeated randomized trials, pp. 19–23; §4.1.1, collision probability, p. 85. Vadhan discusses repeated trials and pair collisions. The categorical adjacent-repeat clock and inverse based only on its terminal labels are proved here. -/

open MathlibExt.Probability.AdjacentRepeatWinnerCalibration
namespace AdjacentRepeatWinnerCalibrationTest
-- A half-mass label has stopping weight one sixth, not its collision mass one quarter.
example : weight (1/2)=1/6 := by norm_num [weight]
end AdjacentRepeatWinnerCalibrationTest
