/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ShiftedClockLeadReadouts
import Mathlib.Tactic

/-! # A delayed start for censored geometric clock gaps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent repetitions, pp. 24–25. Vadhan uses independent repeated draws. The signed-gap observables and their shifted-arm calibration are proved here. -/

namespace ShiftedClockLeadReadoutsTest
open MathlibExt.Probability.ShiftedClockLeadReadouts
example : readings (1/2) (1/3) 1 2 3 4 5=readings (1/2) (1/3) 2 4 (3/2) 2 5 := by
  norm_num [readings]
end ShiftedClockLeadReadoutsTest
