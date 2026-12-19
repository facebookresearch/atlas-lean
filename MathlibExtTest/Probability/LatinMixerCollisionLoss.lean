/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LatinMixerCollisionLoss
import Mathlib.Tactic

/-! # Collision loss of Latin-square source mixing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, Definition 6.7, pp. 171–172; §6.4, Problem 6.10, pp. 207–208. Vadhan defines collision probability and gives a uniform additive mask in a secrecy exercise. This result treats a general Latin table and two independent nonuniform inputs; it does not claim uniform output. -/

open MathlibExt.Probability.LatinMixerCollisionLoss
namespace LatinMixerCollisionLossTest
-- Two biased independent input bits with weights 3/4 and 1/4 yield mass 5/8 on
-- equality and 3/8 on inequality. The Latin mixer improves collisions but is not fair.
private noncomputable def p (b : Bool) : ℝ := if b then 1/4 else 3/4
example : mix Bool.xor p p false=5/8 ∧ mix Bool.xor p p true=3/8 := by
  norm_num [mix,Fintype.sum_bool,p]
end LatinMixerCollisionLossTest
