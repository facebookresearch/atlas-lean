/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AnonymousCollisionThreeCohortFiber
import Mathlib.Tactic

/-! # Anonymous endpoints in three collision cohorts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2, collision probability, p. 180. Vadhan analyzes the collision probability of independently sampled values. This heterogeneous-source conditioned-cohort inverse is derived here. -/

namespace AnonymousCollisionThreeCohortFiberTest
open MathlibExt.Probability.AnonymousCollisionThreeCohortFiber

example : fits (fun _ : Bool ↦ 1/2) (fun _ ↦ 1/2) (fun _ ↦ 1/2)
    (fun i ↦ if i then 1/4 else 3/4) (fun i ↦ if i then 3/4 else 1/4) (3/8) (3/8) := by
  intro i; cases i <;> norm_num

end AnonymousCollisionThreeCohortFiberTest
