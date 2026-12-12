/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CyclicDoubleStepCensoring
import Mathlib.Tactic

/-! # Two-tick displacement conditioned on leaving the start

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions and self-loops, pp. 35–37. Vadhan describes directed walk matrices with loops. The two-tick censored experiment and its cyclic inverse are proved here. -/

namespace CyclicDoubleStepCensoringTest
open MathlibExt.Probability.CyclicDoubleStepCensoring
example : propagate (fun _ ↦ 1/3) (1/2) 2 = 1/2 := by norm_num [propagate]
end CyclicDoubleStepCensoringTest
