/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CoupledSkipOrderIdentification
import Mathlib.Tactic

/-! # Binary walks under coupled skip orders

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan models finite walks by transitions. The two skip orders, common hidden clock and exclusion of the opposite-sign alias are derived here. -/

namespace CoupledSkipOrderIdentificationTest
open MathlibExt.Probability.CoupledSkipOrderIdentification

example : arms 0 (-1/2) (1/2) 1 = (-1/8,-5/16) := by norm_num [arms]

end CoupledSkipOrderIdentificationTest
