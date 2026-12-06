/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.PrescribedMarginScalingTriangular
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks for the triangular margin-scaling limit -/

open Filter SinkhornMargins Topology

local notation "triangularIterates" =>
  marginScalingTable (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => 1) (fun _ => 1)

example : triangularIterates 0 = !![1, 1; 0, 1] := marginScalingTable_zero _ _ _

-- This distinguishes a complete row-then-column cycle from the reversed order.
private lemma firstCycle : triangularIterates 1 = !![1, 1 / 3; 0, 2 / 3] := by
  rw [marginScalingTable_succ _ _ _ 0, marginScalingTable_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [scaleRows, scaleColumns, rowTotals, colTotals, Fin.sum_univ_two]

private lemma secondCycle : triangularIterates 2 = !![1, 1 / 5; 0, 4 / 5] := by
  rw [marginScalingTable_succ _ _ _ 1, firstCycle]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [scaleRows, scaleColumns, rowTotals, colTotals, Fin.sum_univ_two]

-- The structural zero stays zero at every finite cycle.
example (k : ℕ) : triangularIterates k 1 0 = 0 := by
  simp [marginScalingTable, scaledTable]

-- The upper-right entry is still positive after two cycles, but has limit zero.
example : 0 < triangularIterates 2 0 1 ∧
    Tendsto (fun k => triangularIterates k 0 1) atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · rw [secondCycle]
    norm_num
  · simpa using tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp marginScalingTable_upperTriangular_tendsto_one (0 : Fin 2)) (1 : Fin 2)
