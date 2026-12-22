/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MissedLapEfficiencyInterval
import Mathlib.Tactic

/-! # Detection efficiencies for missed two-stage laps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan uses transition probabilities to describe finite walks. The missed-lap recurrence and exact efficiency interval are derived here. -/

namespace MissedLapEfficiencyIntervalTest
open MathlibExt.Probability.MissedLapEfficiencyInterval

example : mass (1/2) (1/2) (1/2) 2=7/64 := by norm_num [mass]

end MissedLapEfficiencyIntervalTest
