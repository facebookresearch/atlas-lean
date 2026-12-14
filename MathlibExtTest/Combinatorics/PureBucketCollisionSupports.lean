/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PureBucketCollisionSupports
import Mathlib.Tactic

/-! # Finding pure keys in a bucket-weighted collision table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, address laws and collisions, pp. 64–67. Vadhan studies hashing and collisions. The unknown sensor weights, latent anchors and reconstruction are proved here. -/

namespace PureBucketCollisionSupportsTest
open MathlibExt.Combinatorics.PureBucketCollisionSupports
example : detect (fun _ : Bool ↦ 1/2) (fun b ↦ if b then 1 else 0) (fun _ ↦ 1/2) = 1/4 := by
  norm_num [detect,Fintype.sum_bool]
end PureBucketCollisionSupportsTest
