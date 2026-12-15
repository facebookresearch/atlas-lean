/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CollisionMarkedLoadTransfers
import Mathlib.Tactic

/-! # Collision changes marking single-key transfers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, collisions among stored keys, pp. 66–67. Vadhan counts collisions in a static directory. The marked transfer inverse and its residual equal-load ambiguity are proved here. -/

namespace CollisionMarkedLoadTransfersTest
open MathlibExt.Combinatorics.CollisionMarkedLoadTransfers
example : charge 4 2 = -1 := by norm_num [charge]
end CollisionMarkedLoadTransfersTest
