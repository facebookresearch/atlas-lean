/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIteration
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Zero and signed entries in odd polar iteration

## References

- [N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express*
  (§1 notation and §2)][amsel2026polarExpress].
-/

@[expose] public section

namespace Matrix

variable {m n r : ℕ}

open scoped Classical in
/-- Keeping only nonzero diagonal entries and their corresponding columns
leaves the represented matrix unchanged and preserves orthonormality.
In particular, a nonnegative diagonal becomes strictly positive after
restriction. Signed entries need not be made positive to use this identity.

Derived here by reindexing the diagonal sum over its support.

Source: [N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express*
(§1, notation for the rank-reduced SVD, and §2)][amsel2026polarExpress]. -/
theorem restrict_diagonal_orthonormal_factors
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    let U' := U.submatrix id (fun i : {j // d j ≠ 0} => i.val)
    let V' := V.submatrix id (fun i : {j // d j ≠ 0} => i.val)
    U'ᵀ * U' = 1 ∧ V'ᵀ * V' = 1 ∧
      U' * diagonal (fun i : {j // d j ≠ 0} => d i.val) * V'ᵀ = U * diagonal d * Vᵀ := by
  dsimp only
  have hframe {a : ℕ} (W : Matrix (Fin a) (Fin r) ℝ) (hW : Wᵀ * W = 1) :
      let W' := W.submatrix id (fun i : {j // d j ≠ 0} => i.val)
      W'ᵀ * W' = 1 := by
    dsimp only
    ext i j
    change (Wᵀ * W) i.val j.val = _
    rw [hW]
    simp only [Matrix.one_apply, Subtype.val_inj]
  refine ⟨hframe U hU, hframe V hV, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [transpose_apply, mul_diagonal, submatrix_apply, id_eq]
  rw [← Finset.sum_subtype (p := fun k => d k ≠ 0) (Finset.univ.filter (fun k => d k ≠ 0))
    (fun k => by simp) (fun k => U i k * d k * V j k)]
  apply Finset.sum_filter_of_ne
  intro k _ hk
  by_contra hz
  exact hk (by simp [hz])

open scoped Classical in
/-- For orthonormal column frames, the rank of their product with a
(possibly signed) diagonal is exactly the number of its nonzero entries.
In particular, zero slots in the factorization do not count toward the rank.

Derived here by compressing back to the diagonal using the transpose frames.

Source: [N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express*
(§1, notation for the rank-reduced SVD, and §2)][amsel2026polarExpress]. -/
theorem rank_orthonormal_factors_diagonal
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    (U * diagonal d * Vᵀ).rank = Fintype.card {i // d i ≠ 0} := by
  rw [← rank_diagonal]
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · have he : Uᵀ * (U * diagonal d * Vᵀ) * V = diagonal d := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul, hV, Matrix.mul_one]
    calc (diagonal d).rank = (Uᵀ * (U * diagonal d * Vᵀ) * V).rank := congrArg Matrix.rank he.symm
      _ ≤ (U * diagonal d * Vᵀ).rank :=
        (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end Matrix
