/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OneMergeReserveCollisionFrontier
import Mathlib.Tactic

/-! # Capped ordinary labels and the cost of one adverse merger

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2, collision probability, p. 180. Vadhan uses collision probability for finite output laws. The adverse merge, reserve allocation and equality classification are derived here. -/

namespace OneMergeReserveCollisionFrontierTest
open MathlibExt.InformationTheory.OneMergeReserveCollisionFrontier

example : covers (fun _ : Unit ↦ 1) 2 4 1 37 := by
  norm_num [covers]

end OneMergeReserveCollisionFrontierTest
