/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedDwellClockCumulants
import Mathlib.Tactic

/-! # Two-bank holding times with an unknown physical clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan represents walk steps by a transition matrix. The two-stage holding-time model and its calibrated cumulant inverse are derived here. -/

namespace PairedDwellClockCumulantsTest
open MathlibExt.Probability.PairedDwellClockCumulants

example : timing 2 1 3 5 2 3=(8,14,65) := by norm_num [timing]

end PairedDwellClockCumulantsTest
