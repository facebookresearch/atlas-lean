/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FreshHashCollisionCascades
import Mathlib.Tactic

/-! # First collision across successive hash stages

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.4(1), pp. 74–75. Vadhan defines pairwise uniform outputs and suggests composing two function families in an exercise. The off-diagonal recursion and multi-stage product laws are derived here. -/

open MathlibExt.Probability.FreshHashCollisionCascades Finset
namespace FreshHashCollisionCascadesTest
-- A fair stage either keeps its input or sends every key to false. With independent draws
-- the second stage causes the first collision with probability 1/4; half survive one stage.
private noncomputable def stage : Stage Bool Bool where
  weight := fun _ ↦ 1/2
  map r i := r && i
  positive := by intro; norm_num
  total := by norm_num [Fintype.sum_bool]
example : survive [stage,stage] true false = 1/4 ∧ first stage [stage] true false = 1/4 := by
  norm_num [survive,first,hazard,stage,Fintype.sum_bool]
-- Reusing the same seed instead gives two surviving inputs on the same one of two seeds.
example : #{r : Bool | stage.map r (stage.map r true) ≠ stage.map r (stage.map r false)} = 1 := by
  decide +kernel
end FreshHashCollisionCascadesTest
