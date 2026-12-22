/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SuccessorReplicaOriginOrientation
import Mathlib.Tactic

/-! # Origin ambiguity in successor-read cycles

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, pp. 22–23. Vadhan discusses independent repetitions. The common unreported origin, its private forwarding probability and the unknown successor permutation are introduced here. -/

namespace SuccessorReplicaOriginOrientationTest
open MathlibExt.Probability.SuccessorReplicaOriginOrientation

example : mixed (Equiv.refl Bool) (fun _ ↦ 1/2) (fun _ ↦ 2/3) true false=0 := by simp [mixed]

end SuccessorReplicaOriginOrientationTest
