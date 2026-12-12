/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Optimization.ConvexFusion

/-! Three-observation tests for quadratic clustering with pairwise fusion. -/

namespace MathlibExtTest.Analysis.Optimization.ConvexFusion

open MathlibExt.Analysis.Optimization.ConvexFusion
open scoped NNReal

private noncomputable def y : Fin 3 → ℝ := ![0, 1 / 4, 1]
private def a : Fin 3 → ℝ := ![1, 1, 2]

private theorem apos (i : Fin 3) : 0 < a i := by fin_cases i <;> norm_num [a]

-- The unpenalized vector is recovered even with unequal precisions.
example (x : Fin 3 → ℝ) :
    IsMinOn (quadraticObjective a y (fun _ _ => 1) 0) Set.univ x ↔ x = ![0, 1 / 4, 1] :=
  quadraticFit_zero_iff a y apos _ _

-- Full fusion is at the weighted mean 9/16, not the ordinary mean 5/12.
example (x : Fin 3 → ℝ) : IsMinOn (quadraticObjective a y (fun _ _ => 1) 2) Set.univ x ↔
    x = fun _ => 9 / 16 := by
  apply completeFusion_of_bound a y apos _ _ (0 : Fin 3)
  · norm_num [a, y, Fin.sum_univ_three]
  · intro i _; fin_cases i <;> norm_num [a, y]

-- Before complete fusion the tied low cluster has shifted up from its raw mean of zero.
-- The third fit shifts down by twice as much; all three still sum to one.
example : IsMinOn (quadraticObjective (fun _ => 1) ![0, 0, 1] (fun _ _ => 1) (1 / 6))
    Set.univ (![1 / 6, 1 / 6, 2 / 3] : Fin 3 → ℝ) := by
  apply isMinOn_univ_iff.mpr
  intro z
  norm_num [quadraticObjective, fusionPenalty, Fin.sum_univ_three, abs_sub_comm (z 2) (z 0),
    abs_sub_comm (z 2) (z 1), abs_sub_comm (z 1) (z 0)]
  nlinarith only [sq_nonneg (z 0 - 1 / 6), sq_nonneg (z 1 - 1 / 6), sq_nonneg (z 2 - 2 / 3),
    abs_nonneg (z 0 - z 1), neg_le_abs (z 0 - z 2), neg_le_abs (z 1 - z 2)]

-- Disconnected observations need not fuse, however high the tuning parameter is.
example (lam : ℝ≥0) : IsMinOn (quadraticObjective a y (fun _ _ => 0) lam) Set.univ y := by
  have h := (quadraticFit_zero_iff a y apos (fun _ _ => 0) y).mpr rfl
  apply isMinOn_univ_iff.mpr
  intro z
  simpa [quadraticObjective, fusionPenalty] using isMinOn_univ_iff.mp h z

end MathlibExtTest.Analysis.Optimization.ConvexFusion
