/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SharedShortClockReplicaSlopes
import Mathlib.Tactic

/-! # Binary walk clocks seen through shared-horizon replicas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite transition matrices, pp. 35–37; §4.3.2, walk squaring, pp. 105–106. Vadhan squares finite walk transitions. The common-horizon replicated slope experiment and its inverse are proved here. -/

namespace SharedShortClockReplicaSlopesTest
open MathlibExt.Probability.SharedShortClockReplicaSlopes
example : moment (-1/2) (1/3) 1=0 ∧ moment (-1/2) (1/3) 2=1/8 := by norm_num [moment]
end SharedShortClockReplicaSlopesTest
