/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AlternatingSpillPedestalClock
import Mathlib.Tactic

/-! # Alternating directory spill with static readout offsets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static address hashing, p. 67. Vadhan describes a static bucket table. The opposite-direction spill readouts and their calibration obstruction are derived here. -/

namespace AlternatingSpillPedestalClockTest
open MathlibExt.Combinatorics.AlternatingSpillPedestalClock

example : spill (Equiv.refl Bool) (3/7) (fun _ ↦ 4) true=4 := by norm_num [spill]

end AlternatingSpillPedestalClockTest
