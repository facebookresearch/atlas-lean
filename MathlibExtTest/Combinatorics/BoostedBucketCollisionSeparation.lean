/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BoostedBucketCollisionSeparation
import Mathlib.Tactic

/-! # Collision response to positive bucket boosts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan discusses collisions at static addresses. The two-strength separation and the admissibility of a single-strength alternative are derived here. -/

namespace BoostedBucketCollisionSeparationTest
open MathlibExt.Combinatorics.BoostedBucketCollisionSeparation

example : readout (1/2) (1/2) 1=5/9 := by norm_num [readout]

end BoostedBucketCollisionSeparationTest
