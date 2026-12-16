/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MidpointBoostWalkRecovery
import Mathlib.Tactic

/-! # Intermediate-state boosts from one starting site

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions, pp. 35–37; §4.3.2, walk squaring, pp. 105–106. Vadhan represents walks by transition matrices. Recovery from two levels of selective intermediate reweighting is derived here. -/

namespace MidpointBoostWalkRecoveryTest
open MathlibExt.Probability.MidpointBoostWalkRecovery
example : boost (1/2) (1/4) 1 1=3/5 ∧ boost (1/2) (1/4) 1 2=2/3 := by
  norm_num [boost]
end MidpointBoostWalkRecoveryTest
