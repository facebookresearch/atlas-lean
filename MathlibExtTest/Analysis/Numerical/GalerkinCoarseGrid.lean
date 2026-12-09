/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.GalerkinCoarseGrid
import Lean.Elab.Tactic.Omega
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Matrix

namespace Matrix

private noncomputable def fourIntervalLevel : TwoGridLevel ℝ (Fin 3) (Fin 1) where
  A := dirichletMatrix1D 3 (1 / 4)
  B := 0
  Q := linearProlongation1D 1
  P := fullWeighting1D 1

-- Independent expansion of P * A * Q at h = 1/4: the coarse diagonal is 2/(1/2)^2.
example : fourIntervalLevel.coarseMatrix = !![8] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [TwoGridLevel.coarseMatrix, fourIntervalLevel, dirichletMatrix1D, dirichletStencil1D,
      fullWeighting1D, linearProlongation1D, Matrix.mul_apply, Fin.sum_univ_succ]

private noncomputable def sixIntervalLevel : TwoGridLevel ℝ (Fin 5) (Fin 2) where
  A := dirichletMatrix1D 5 (1 / 6)
  B := 0
  Q := linearProlongation1D 2
  P := fullWeighting1D 2

-- The h = 1/6 product gives the H = 1/3 stencil, including both negative off-diagonals.
example : sixIntervalLevel.coarseMatrix = !![18, -9; -9, 18] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [TwoGridLevel.coarseMatrix, sixIntervalLevel, dirichletMatrix1D, dirichletStencil1D,
      fullWeighting1D, linearProlongation1D, Matrix.mul_apply, Fin.sum_univ_succ]

-- The first normalized fine stencil column after prolongation cancels at the midpoints,
-- including the fine node next to the left boundary.
example : (sixIntervalLevel.A * sixIntervalLevel.Q) 0 0 = 0 ∧
    (sixIntervalLevel.A * sixIntervalLevel.Q) 1 0 = 36 ∧
    (sixIntervalLevel.A * sixIntervalLevel.Q) 2 0 = 0 ∧
    (sixIntervalLevel.A * sixIntervalLevel.Q) 3 0 = -18 ∧
    (sixIntervalLevel.A * sixIntervalLevel.Q) 4 0 = 0 := by
  norm_num [sixIntervalLevel, dirichletMatrix1D, dirichletStencil1D, linearProlongation1D,
    Matrix.mul_apply, Fin.sum_univ_succ]

-- The child can already be a recursive hierarchy; only its operator index changes.
noncomputable example {m : ℕ} (g : TwoGridLevel ℝ (Fin (2 * m + 1)) (Fin m))
    (hA : g.A = dirichletMatrix1D (2 * m + 1) (1 / (2 * ((m : ℝ) + 1))))
    (hQ : g.Q = linearProlongation1D m) (hP : g.P = fullWeighting1D m)
    (child : MultigridHierarchy ℝ (dirichletMatrix1D m (1 / ((m : ℝ) + 1)))) :
    MultigridHierarchy ℝ g.A := by
  refine .finer g (by omega) ?_
  rwa [g.coarseMatrix_eq_dirichletMatrix1D hA hQ hP]

private noncomputable def symmetryLevel : TwoGridLevel ℝ (Fin 2) (Fin 1) where
  A := !![1, 0; 0, 2]
  B := !![0, 1; 0, 0]
  Q := !![0; 1]
  P := (1 / 2 : ℝ) • (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ

private theorem symmetryLevel_coarse : symmetryLevel.coarseMatrix = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [TwoGridLevel.coarseMatrix, symmetryLevel, Matrix.mul_apply, Fin.sum_univ_succ]

-- B is nonsymmetric and the coarse correction is nonzero. The off-diagonals of E
-- differ, whereas the off-diagonals of A * E agree and are nonzero.
example : symmetryLevel.errorMatrix = !![1, -2; -1, 2] ∧
    symmetryLevel.A * symmetryLevel.errorMatrix = !![1, -2; -2, 4] := by
  have hinv : symmetryLevel.coarseMatrix⁻¹ = 1 := by rw [symmetryLevel_coarse, inv_one]
  have hE : symmetryLevel.errorMatrix = !![1, -2; -1, 2] := by
    simp only [TwoGridLevel.errorMatrix, hinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [symmetryLevel, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two,
        Matrix.one_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.vecHead, Matrix.vecTail]
  refine ⟨hE, ?_⟩
  rw [hE]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [symmetryLevel, Matrix.mul_apply, Fin.sum_univ_succ]

end Matrix
