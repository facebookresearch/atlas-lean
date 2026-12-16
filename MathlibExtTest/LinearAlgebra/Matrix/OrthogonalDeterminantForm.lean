/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.OrthogonalDeterminantForm

/-! # Tests for the determinant refinement of the orthogonal block form -/

open Matrix
open MetaMathlibExt.Matrix (planarRotation)

-- With two negative lines the theorem must produce a half-turn, not two scalar blocks.
example : ∃ θ : ℝ, planarRotation θ = -1 := by
  let U := (-1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hU : U ∈ orthogonalGroup (Fin 2) ℝ := by rw [mem_orthogonalGroup_iff']; simp [U]
  obtain ⟨P, hP, k, r, φ, e, h⟩ := U.exists_rotation_blocks_of_det_sign hU 0 (by simp [U, det_neg])
  have hm : Pᵀ * U * P = -1 := by simp [U, (mem_orthogonalGroup_iff' _ _).mp hP]
  rw [hm] at h
  have hr : r = 0 := by
    by_contra hr
    let i : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    have hi := congrFun (congrFun h (.inr (.inl i))) (.inr (.inl i))
    norm_num [submatrix_apply] at hi
  have hc := Fintype.card_congr e
  simp [hr] at hc
  have hk : 0 < k := by omega
  let i : Fin k := ⟨0, hk⟩
  refine ⟨φ i, ?_⟩
  ext p q
  have hpq := congrFun (congrFun h (.inl (p, i))) (.inl (q, i))
  simpa [submatrix_apply, Matrix.one_apply] using hpq.symm

-- An improper rotation has one reflected line; the remaining coordinates occur in planes or
-- in the fixed subspace. The count is forced by the block indexing, not an input hypothesis.
example {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hU : U ∈ orthogonalGroup (Fin n) ℝ)
    (hd : U.det = -1) :
    ∃ (k r : ℕ), 2 * k + r + 1 = n ∧
      ∃ (P : Matrix (Fin n) (Fin n) ℝ), P ∈ orthogonalGroup (Fin n) ℝ ∧
        ∃ (φ : Fin k → ℝ) (e : (Fin 2 × Fin k) ⊕ (Fin r ⊕ Fin 1) ≃ Fin n),
          (Pᵀ * U * P).submatrix e e = fromBlocks (blockDiagonal fun i ↦ planarRotation (φ i))
            0 0 (fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0 (-1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  obtain ⟨P, hP, k, r, φ, e, h⟩ := U.exists_rotation_blocks_of_det_sign hU 1 (by simpa using hd)
  refine ⟨k, r, ?_, P, hP, φ, e, h⟩
  simpa [Nat.add_assoc] using Fintype.card_congr e
