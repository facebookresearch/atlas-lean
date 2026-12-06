/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.UlamDiscretization
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Regression examples for the doubling map, the right endpoint, the row convention,
and transfer with the identity map. -/

open MathlibExt.Dynamics.UlamDiscretization MeasureTheory Set
open scoped Matrix

private theorem cell_zero : cell 1 0 = Ico (0 : ℝ) (1 / 2) := by
  norm_num [cell]

private theorem cell_one : cell 1 1 = Icc (1 / 2 : ℝ) 1 := by
  norm_num [cell]

/-- With two equal cells, every doubling-map transition has probability one half. -/
example : transitionMatrix 1 doublingMap = !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [transitionMatrix_doublingMap_apply 1 1 (by decide)]

/-- Four equal cells distinguish the two destination pairs, and distinguish the matrix
from its transpose. In particular the right branch has the same rows as the left branch. -/
example : transitionMatrix 3 doublingMap =
    !![1 / 2, 1 / 2, 0, 0; 0, 0, 1 / 2, 1 / 2; 1 / 2, 1 / 2, 0, 0; 0, 0, 1 / 2, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [transitionMatrix_doublingMap_apply 3 2 (by decide)]

/-- The endpoint representative agrees with `2*x mod 1` at the two points that wrap to zero. -/
example : doublingMap (1 / 2) = 0 ∧ doublingMap 1 = 0 := by norm_num [doublingMap]

/-- A constant map to the right endpoint puts all the mass in the last column. No
nonsingularity assumption is needed to define or compute its discretization. -/
example : transitionMatrix 1 (fun _ => 1) = !![0, 1; 0, 1] := by
  have h₀ : (fun _ : ℝ => (1 : ℝ)) ⁻¹' cell 1 0 = ∅ := by
    ext x
    norm_num [cell_zero]
  have h₁ : (fun _ : ℝ => (1 : ℝ)) ⁻¹' cell 1 1 = univ := by
    ext x
    norm_num [cell_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transitionMatrix, h₀, h₁, unitMeasure_real_cell]

private theorem identity_matrix (n : ℕ) : transitionMatrix n id = 1 := by
  ext i j
  change (n + 1 : ℝ) * unitMeasure.real (cell n i ∩ cell n j) = (1 : Matrix _ _ ℝ) i j
  by_cases h : i = j
  · subst j
    rw [inter_self, unitMeasure_real_cell, Matrix.one_apply_eq]
    exact mul_div_cancel₀ 1 (by positivity)
  · rw [Set.disjoint_iff_inter_eq_empty.mp (pairwiseDisjoint_cell n h), Matrix.one_apply_ne h]
    simp

/-- The identity map transfers a signed step density back to the same step density after
averaging, with no positivity or unit-mass assumption on the row of coefficients. -/
example (v : Fin 2 → ℝ) : cellAverage 1 (transferStep 1 id v) = stepDensity 1 v := by
  have h : unitMeasure.map id ≪ unitMeasure := by rw [Measure.map_id]
  rw [cellAverage_transferStep 1 measurable_id h, identity_matrix, Matrix.vecMul_one]
