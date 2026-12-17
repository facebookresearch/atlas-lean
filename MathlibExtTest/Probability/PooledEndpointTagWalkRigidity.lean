/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PooledEndpointTagWalkRigidity
import Mathlib.Tactic

/-! # Pooled endpoint tags on walk steps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, transition matrices, p. 36. Vadhan represents a walk by its transition matrix. This inverse for an unnormalized endpoint-sum detector is derived here. -/

namespace PooledEndpointTagWalkRigidityTest
open MathlibExt.Probability.PooledEndpointTagWalkRigidity

example : tagged (fun i j : Bool ↦ if i=j then 0 else 1) (fun i ↦ if i then 1 else 2) true false =
    tagged (fun i j : Bool ↦ if i=j then 0 else 1) (fun _ ↦ 3/2) true false := by norm_num [tagged]

end PooledEndpointTagWalkRigidityTest
