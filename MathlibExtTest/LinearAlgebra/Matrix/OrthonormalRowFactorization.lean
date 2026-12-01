/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.OrthonormalRowFactorization
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Matrix

-- Two dependent nonzero rows in three columns need exactly one orthonormal direction.
private def dependentRows : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.vecMulVec ![1, 2] ![1, 0, 1]

private theorem dependentRows_rank : dependentRows.rank = 1 := by
  refine le_antisymm ?_ ?_
  · exact Matrix.rank_vecMulVec_le _ _
  let r : Fin 1 → Fin 2 := fun _ => 0
  let c : Fin 1 → Fin 3 := fun _ => 0
  have hsub : dependentRows.submatrix r c = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [dependentRows, r, c, Matrix.submatrix, Matrix.vecMulVec, Matrix.one_apply]
  simpa [hsub] using dependentRows.rank_submatrix_le r c

-- The theorem accepts a known rank without a separate transport lemma.
example :
    ∃ (C : Matrix (Fin 2) (Fin 1) ℝ) (H : Matrix (Fin 1) (Fin 3) ℝ),
      dependentRows = C * H ∧ H * Hᵀ = 1 :=
  dependentRows.exists_orthonormal_row_factorization dependentRows_rank

-- Zero rank is represented by an empty inner dimension, not a padded one-dimensional basis.
example :
    ∃ (C : Matrix (Fin 2) (Fin 0) ℝ) (H : Matrix (Fin 0) (Fin 3) ℝ),
      (0 : Matrix (Fin 2) (Fin 3) ℝ) = C * H ∧ H * Hᵀ = 1 :=
  (0 : Matrix (Fin 2) (Fin 3) ℝ).exists_orthonormal_row_factorization Matrix.rank_zero

-- No nonemptiness assumption is needed. The rank can be used directly.
example (A : Matrix (Fin 2) (Fin 0) ℝ) :
    ∃ (C : Matrix (Fin 2) (Fin A.rank) ℝ) (H : Matrix (Fin A.rank) (Fin 0) ℝ),
      A = C * H ∧ H * Hᵀ = 1 :=
  A.exists_orthonormal_row_factorization rfl
