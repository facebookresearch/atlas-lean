/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.GeometricThreeBucketCollisionTwin
import Mathlib.Tactic

/-! # Three-bucket conditional collision twins

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan considers static bucket collisions. The pair-conditioned and pooled observations and their geometric-progression ambiguity are derived here. -/

namespace GeometricThreeBucketCollisionTwinTest
open MathlibExt.Combinatorics.GeometricThreeBucketCollisionTwin

example : profile (1/2) 2=profile 2 (1/2) := by norm_num [profile]

end GeometricThreeBucketCollisionTwinTest
