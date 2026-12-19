/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.StrictRankCollisionTwin
import Mathlib.Tactic

/-! # Strict rank ratios of address masses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan uses static bucket addresses. The observations by ordered address rank and the collision-resolved ambiguity are derived here. -/

namespace StrictRankCollisionTwinTest
open MathlibExt.Combinatorics.StrictRankCollisionTwin

example : ray (fun i ↦ (i:ℝ)/4) 2 = -2 := by norm_num [ray]

end StrictRankCollisionTwinTest
