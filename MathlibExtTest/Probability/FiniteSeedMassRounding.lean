/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiniteSeedMassRounding
import Mathlib.Tactic

/-! # Optimal fixed-seed mass rounding

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.2, p. 41; §6.1.1, Definition 6.2 and Lemma 6.3(7), p. 169. Vadhan asks about changing the random choice model and identifies statistical distance with half the one-norm. Optimal allocation for a fixed seed count is derived here. -/

open MathlibExt.Probability.FiniteSeedMassRounding Finset
namespace FiniteSeedMassRoundingTest
-- Four seeds approximate (0.4,0.35,0.25) by counts (2,1,1); putting the extra count on
-- the second output instead raises the shortfall from 2/5 to 3/5 of one seed.
private noncomputable def x : Fin 3 → ℝ := ![8/5,7/5,1]
example : shortfall x ![2,1,1] = 2/5 ∧ shortfall x ![1,2,1] = 3/5 := by
  norm_num [shortfall,x,Fin.sum_univ_succ]
-- Overshooting a coordinate by more than one count is allowed among competitors.
example : shortfall x ![4,0,0] = 12/5 := by norm_num [shortfall,x,Fin.sum_univ_succ]
end FiniteSeedMassRoundingTest
