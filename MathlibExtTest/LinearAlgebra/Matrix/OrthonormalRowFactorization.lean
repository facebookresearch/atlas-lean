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

private theorem factorization_at_rank (A : Matrix (Fin 2) (Fin 3) ℝ) (r : ℕ)
    (hr : A.rank = r) :
    ∃ (C : Matrix (Fin 2) (Fin r) ℝ) (H : Matrix (Fin r) (Fin 3) ℝ),
      A = C * H ∧ H * Hᵀ = 1 := by
  subst r
  exact A.exists_orthonormal_row_factorization

example :
    ∃ (C : Matrix (Fin 2) (Fin 1) ℝ) (H : Matrix (Fin 1) (Fin 3) ℝ),
      dependentRows = C * H ∧ H * Hᵀ = 1 :=
  factorization_at_rank dependentRows 1 dependentRows_rank

-- Zero rank is represented by an empty inner dimension, not a padded one-dimensional basis.
example :
    ∃ (C : Matrix (Fin 2) (Fin 0) ℝ) (H : Matrix (Fin 0) (Fin 3) ℝ),
      (0 : Matrix (Fin 2) (Fin 3) ℝ) = C * H ∧ H * Hᵀ = 1 :=
  factorization_at_rank 0 0 Matrix.rank_zero

-- Full row rank can require two directions; the bound is on the inner dimension.
example (G : Matrix (Fin 2) (Fin 3) ℝ) :
    ∃ k ≤ 2, ∃ (C : Matrix (Fin 2) (Fin k) ℝ) (H : Matrix (Fin k) (Fin 3) ℝ),
      G = C * H ∧ H * Hᵀ = 1 := by
  simpa using Matrix.exists_orthonormal_row_factorization_mul (1 : Matrix (Fin 2) (Fin 2) ℝ) G

-- Even when no supplied factors exist, the product theorem applies and forces zero directions.
example (Γ : Matrix (Fin 2) (Fin 0) ℝ) (G : Matrix (Fin 0) (Fin 3) ℝ) :
    ∃ (C : Matrix (Fin 2) (Fin 0) ℝ) (H : Matrix (Fin 0) (Fin 3) ℝ),
      Γ * G = C * H ∧ H * Hᵀ = 1 := by
  obtain ⟨k, hk, C, H, h₁, h₂⟩ := Matrix.exists_orthonormal_row_factorization_mul Γ G
  have h0 : k = 0 := Nat.le_zero.mp (by simpa using hk)
  subst k
  exact ⟨C, H, h₁, h₂⟩
