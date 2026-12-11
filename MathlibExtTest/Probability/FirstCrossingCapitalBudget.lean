/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FirstCrossingCapitalBudget
import Mathlib.Tactic

/-! # First crossings on finite betting trees

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Lemma 2.20, p. 22. Vadhan states a tail bound at a fixed time for one nonnegative variable. The finite adaptive crossing accounting and equality conditions are established here. -/

open MathlibExt.Probability.FirstCrossingCapitalBudget Finset
namespace FirstCrossingCapitalBudgetTest
-- Capital 2 drops to 3 or 0 after one fair coin. The threshold is 5/2. We can account
-- separately for the probability of crossing, the mean overshoot and the mean lost capital.
private noncomputable def v : List Bool → ℝ
  | [] => 2
  | true::_ => 3
  | false::_ => 0
example : accounts (fun _ _ ↦ 1/2) v (5/2) 1 [] = ![1/2,1/4,0,1/2] := by
  funext i; fin_cases i <;> norm_num [accounts,next,v,Fintype.sum_bool]
-- A hit at time zero is recorded even if no later step is taken.
example : accounts (fun _ _ ↦ 1/2) v 1 0 [] = ![1,1,0,0] := by
  funext i; fin_cases i <;> norm_num [accounts,v]
end FirstCrossingCapitalBudgetTest
