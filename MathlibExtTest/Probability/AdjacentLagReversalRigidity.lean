/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AdjacentLagReversalRigidity
import Mathlib.Tactic

/-! # Reversal detection from endpoint collisions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions and powers, pp. 35–37; §4.2, walk observations, pp. 92–93. Vadhan models walks by transition matrices. The endpoint collision experiment and its adjacent-lag rigidity and counterexample are proved here. -/

open MathlibExt.Probability.AdjacentLagReversalRigidity
namespace AdjacentLagReversalRigidityTest
example : collision (fun _ : Unit ↦ 1) (1 : Matrix Unit Unit ℝ) 1=1 := by
  norm_num [collision,Matrix.one_apply]
end AdjacentLagReversalRigidityTest
