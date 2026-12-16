/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.Factorizations.SchurEigenvalueBound
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Module Matrix Polynomial Complex LinearMap
open scoped ComplexInnerProductSpace

noncomputable section

private abbrev E := EuclideanSpace ℂ (Fin 2)
private abbrev b := EuclideanSpace.basisFun (Fin 2) ℂ
private abbrev A (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![I, t; 0, I]
private abbrev T (t : ℂ) : End ℂ E := (A t).toLin b.toBasis b.toBasis

-- The two copies of the nonreal root i contribute 2, independently of the off-diagonal
-- entry. The bound applies to any orthonormal basis, not just one triangularizing the matrix.
example (t : ℂ) (c : OrthonormalBasis (Fin 2) ℂ E) : 2 ≤ ∑ j, ‖T t (c j)‖ ^ 2 := by
  have ht : (A t).IsUpperTriangular := by
    intro i j hj; change j.val < i.val at hj
    fin_cases i <;> fin_cases j <;> norm_num at hj
    rfl
  have hc : (T t).charpoly = (X - C I) ^ 2 := by
    rw [Matrix.charpoly_toLin, Matrix.charpoly_of_isUpperTriangular _ ht]
    simp [A, Fin.prod_univ_two, pow_two]
  have h := sum_sq_norm_charpoly_roots_le (T t) c
  norm_num [hc, pow_two, roots_mul (mul_ne_zero (X_sub_C_ne_zero I) (X_sub_C_ne_zero I))] at h ⊢
  exact h

-- The bound is attained for t=0 and is strict for t=1: the exact excess is the squared
-- norm of the off-diagonal entry.
example (t : ℂ) : ∑ j, ‖T t (b j)‖ ^ 2 = 2 + ‖t‖ ^ 2 := by
  have he (i j : Fin 2) : ⟪b i, T t (b j)⟫ = A t i j := by
    rw [← b.repr_apply_apply, ← b.coe_toBasis_repr_apply]
    simpa only [LinearMap.toMatrix_apply, b.coe_toBasis] using
      congrFun (congrFun (LinearMap.toMatrix_toLin b.toBasis b.toBasis (A t)) i) j
  simp_rw [← b.sum_sq_norm_inner_right, he]
  simp [A, Fin.sum_univ_two]; ring
