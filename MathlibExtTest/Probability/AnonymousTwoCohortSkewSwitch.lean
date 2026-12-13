/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AnonymousTwoCohortSkewSwitch
import Mathlib.Tactic

/-! # Anonymous cumulant changes at binary forks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.4, conditional branch choices, pp. 59–60. Vadhan uses conditional scores at a binary prefix. The two-cohort cumulant experiment and ambiguity at complementary branch probabilities are derived here. -/

namespace AnonymousTwoCohortSkewSwitchTest
open MathlibExt.Probability.AnonymousTwoCohortSkewSwitch

example : shift (1/4) (3/4) 2 = (1,0,-3/2) := by norm_num [shift]

end AnonymousTwoCohortSkewSwitchTest
