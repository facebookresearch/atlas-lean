/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairAveragingEnergyBudget
import Mathlib.Tactic

/-! # Energy accounting for random pair averaging

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.50 and Lemma 2.51, pp. 36–37; §4.1.2, Definition 4.5, p. 84. Vadhan iterates a contraction of a fixed regular walk matrix. The stochastic pair update, exact decrement and expected-energy iteration here are derived separately. -/

open MathlibExt.Probability.PairAveragingEnergyBudget Finset
namespace PairAveragingEnergyBudgetTest
-- Starting at (0,2), average distinct endpoints half the time and otherwise stay still.
-- The centered energy starts at two and has expectation one after this single update.
private def f (x : Bool) : ℝ := if x then 2 else 0
private noncomputable def p (e : Bool × Bool) : ℝ := if e.2 then 0 else 1/2
example : energy 1 f = 2 ∧ expected p (energy 1) 1 f = 1 := by
  norm_num [energy,expected,smooth,p,f,Fintype.sum_prod_type,Fintype.sum_bool]
end PairAveragingEnergyBudgetTest
