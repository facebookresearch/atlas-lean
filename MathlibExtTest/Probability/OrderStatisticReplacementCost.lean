/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OrderStatisticReplacementCost
import Mathlib.Tactic

/-! # Priced replacement of an order statistic

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, repetition and majority, pp. 22–23; §2.3.1, oracle sampling, p. 24. Vadhan controls the outcomes of independent repetitions. These are deterministic edit budgets after the observations are known; no independence or probability bound is assumed. -/

open MathlibExt.Probability.OrderStatisticReplacementCost Finset
namespace OrderStatisticReplacementCostTest
-- The middle of 0,0,3 becomes two by changing one zero to two. The other two
-- observations retain their values; this edit pays only for index one.
private def x (i : Fin 3) : ℕ := if i=2 then 3 else 0
private def y (i : Fin 3) : ℕ := if i=1 then 2 else x i
example : atRank y 2 1 1 ∧ bill (fun i ↦ (i.val:ℝ)+1) x y=2 := by
  constructor
  · unfold atRank; decide +kernel
  · unfold bill; rw [sum_filter,Fin.sum_univ_three]; norm_num [x,y]
end OrderStatisticReplacementCostTest
