/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BlindPairTripleBucketCollision
import Mathlib.Tactic

/-! # Bucket pooling under hidden per-label inclusion fees

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2, collision probability, p. 180. Vadhan compares independent draws through collisions. The squared mass of one merged bucket with a separately charged activation cost is used here. -/

namespace BlindPairTripleBucketCollisionTest
open MathlibExt.Combinatorics.BlindPairTripleBucketCollision

example : bill (fun i : Bool ↦ if i then 1/3 else 2/3)
    (fun i ↦ if i then 4 else 1) 2 3 [false,true]=10 := by norm_num [bill]

end BlindPairTripleBucketCollisionTest
