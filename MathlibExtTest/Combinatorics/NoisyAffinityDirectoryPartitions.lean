/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.NoisyAffinityDirectoryPartitions
import Mathlib.Tactic

/-! # Robust recovery of bucket equality behind affine offsets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan uses collisions in a static address table. The noisy off-diagonal partition inverse and sharp uncertainty threshold are derived here. -/

namespace NoisyAffinityDirectoryPartitionsTest
open MathlibExt.Combinatorics.NoisyAffinityDirectoryPartitions

example : affinity id (fun _ : Bool ↦ (1:ℝ)) (fun _ ↦ 1/2) (fun _ ↦ 3) true false=3/2 := by
  norm_num [affinity]

end NoisyAffinityDirectoryPartitionsTest
