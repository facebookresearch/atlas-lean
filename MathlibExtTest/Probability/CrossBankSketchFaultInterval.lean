/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CrossBankSketchFaultInterval
import Mathlib.Tactic

/-! # Opposed energy shifts in a cross-bank sign sketch

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, frequency moment exercise, p. 76. Vadhan treats squared frequency mass in streams. The pair-specific correlation faults and the second- and fourth-cumulant inverse are derived here. -/

namespace CrossBankSketchFaultIntervalTest
open MathlibExt.Probability.CrossBankSketchFaultInterval

example : fault 1 2 (1/2)=(2,-52) := by norm_num [fault]

end CrossBankSketchFaultIntervalTest
