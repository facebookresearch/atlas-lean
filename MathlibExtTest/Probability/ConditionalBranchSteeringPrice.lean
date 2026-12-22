/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ConditionalBranchSteeringPrice
import Mathlib.Tactic

/-! # Cost of steering a conditional-expectation path

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.4.1, conditional expectations along prefixes, pp. 59–60. Vadhan follows a maximizing child in a tree of conditional payoffs. The two-report perturbation cost and exact path identity are derived here. -/

namespace ConditionalBranchSteeringPriceTest
open MathlibExt.Probability.ConditionalBranchSteeringPrice
example : price (fun i ↦ if i=0 then 2 else if i=1 then 5 else 1) 2=4 := by
  norm_num [price,Finset.sum_range_succ]
end ConditionalBranchSteeringPriceTest
