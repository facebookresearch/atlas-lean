/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.MetricSpace.CollapseDistance
import Mathlib.Tactic

noncomputable section
open MetricCollapse Metric TopologicalSpace Set Function Topology

-- The compact two-point fiber actually shortens a distance; neither original point lies in it.
private def marks : Closeds ℝ := ⟨{(0 : ℝ), 10}, (finite_singleton _ |>.insert _).isClosed⟩
private instance : Nonempty marks := ⟨⟨0, by simp [marks]⟩⟩
example : dist (project marks (-1)) (project marks 11) ≤ 2 := by
  rw [dist_project]; apply (min_le_right ..).trans
  have left := infDist_le_dist_of_mem (x := (-1 : ℝ)) (show (0 : ℝ) ∈ marks by simp [marks])
  have right := infDist_le_dist_of_mem (x := (11 : ℝ)) (show (10 : ℝ) ∈ marks by simp [marks])
  norm_num [Real.dist_eq] at left right; linarith

end
