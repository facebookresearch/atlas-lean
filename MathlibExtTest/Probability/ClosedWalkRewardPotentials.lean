/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ClosedWalkRewardPotentials
import Mathlib.Tactic

/-! # Potentials for additive walk rewards

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and the walk transition matrix, pp. 35–36. Vadhan describes walks on directed graphs. The endpoint-reward characterization and stationary centering consequence are derived here. -/

open MathlibExt.Probability.ClosedWalkRewardPotentials
namespace ClosedWalkRewardPotentialsTest
-- A two-edge return paying +2 then -1 earns one. Therefore the rewards cannot be the
-- difference of a state potential, even though each individual edge is deterministic.
private def w (a _ : Bool) : ℝ := if a then -1 else 2
example : Journey (fun a b : Bool ↦ a ≠ b) w false false 1 := by
  have a := (Journey.idle (E := fun a b : Bool ↦ a ≠ b) (w := w) (i := false)).step
    (k := true) (by decide)
  have b := a.step (k := false) (by decide); norm_num [w] at b; exact b
end ClosedWalkRewardPotentialsTest
