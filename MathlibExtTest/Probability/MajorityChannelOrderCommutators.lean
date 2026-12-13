/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MajorityChannelOrderCommutators
import Mathlib.Tactic

/-! # Order-of-operations readouts for majority and a bias channel

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetition and voting, pp. 22–23. Vadhan uses independent majorities to amplify success. The noncommuting channel measurements, their independent readouts and centered-channel exception are derived here. -/

namespace MajorityChannelOrderCommutatorsTest
open MathlibExt.Probability.MajorityChannelOrderCommutators

example : (meter (1/2) 0 1 0 1 0 1).1=3/16 := by norm_num [meter]

end MajorityChannelOrderCommutatorsTest
