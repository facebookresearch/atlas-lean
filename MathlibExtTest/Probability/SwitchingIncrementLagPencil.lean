/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SwitchingIncrementLagPencil
import Mathlib.Tactic

/-! # A hidden interval of switching persistences

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, p. 36. Vadhan follows a walk through powers of a transition kernel. This model runs the sign multipliers under a second, stationary switching process. -/

namespace SwitchingIncrementLagPencilTest
open MathlibExt.Probability.SwitchingIncrementLagPencil

example : (lag 0 (1/2) (1/2) (1/4) 4).1 = (lag 0 (1/3) (1/3) (9/16) 4).1 := by
  norm_num [lag]

end SwitchingIncrementLagPencilTest
