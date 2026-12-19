/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.InclusionBudgetAllocation
import Mathlib.Tactic

/-! # Budgeted inclusion sampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Proposition 3.28 and its proof, pp. 68–69; Definition 3.29, p. 71. Vadhan uses pairwise independence for an average and defines averaging samplers. The unequal-probability estimator, worst-case risk and capped optimal allocation here are local. -/

open MathlibExt.Probability.InclusionBudgetAllocation Finset
namespace InclusionBudgetAllocationTest

-- Envelopes (4,2,1), scale 2: the first two inclusion probabilities saturate at one and
-- the last is one half. A competing allocation (1,3/4,3/4) spends the same budget but
-- raises worst-case risk from 1 to 5/3.
private def a : Fin 3 → ℝ := ![4,2,1]
private noncomputable def q : Fin 3 → ℝ := ![1,3/4,3/4]
example : (∑ i, min 1 (a i/2)) = ∑ i, q i ∧
    risk a (fun i ↦ min 1 (a i/2)) = 1 ∧ risk a q = 5/3 := by
  norm_num [risk,a,q,Fin.sum_univ_succ]
-- A certainty coordinate has no estimation noise, regardless of its value.
example (x : Unit → ℝ) : risk x (fun _ ↦ 1) = 0 := by simp [risk]
end InclusionBudgetAllocationTest
