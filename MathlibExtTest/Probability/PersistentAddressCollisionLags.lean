/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PersistentAddressCollisionLags
import Mathlib.Tactic

/-! # Two-key collisions after independent address refreshes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, collisions, pp. 66–67; §3.5.4, variance, pp. 68–69. Vadhan uses collision probabilities and expands second moments. The persistent address process and its finite-lag inverse are developed here. -/

namespace PersistentAddressCollisionLagsTest
open MathlibExt.Probability.PersistentAddressCollisionLags
example : joint (1/2) (1/4) (1/2) = 5/16 := by norm_num [joint]
end PersistentAddressCollisionLagsTest
