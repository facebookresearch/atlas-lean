/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RankOnePreserver
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.RankOnePreserver

-- Preserving just rank one already forces preservation of every rank.
example {n : ℕ} (hn : 2 ≤ n) (T : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ X, X.rank = 1 → (T X).rank = 1) (X : Matrix (Fin n) (Fin n) ℂ) :
    (T X).rank = X.rank := by
  obtain ⟨P, Q, hP, hQ, he | he⟩ := (preserves_rank_one_iff_mul_or_transpose hn T).mp h <;>
    rw [he X, rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hQ),
      rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hP)]
  exact rank_transpose X

-- Transposition really needs the second alternative: if it were X ↦ PXQ then PQ = QP = I,
-- so it would preserve multiplication. But E₀₁ and E₁₀ do not commute.
example : (∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.rank = 1 → Xᵀ.rank = 1) ∧
    ¬ ∃ P Q : Matrix (Fin 2) (Fin 2) ℂ, ∀ X, Xᵀ = P * X * Q := by
  refine ⟨fun X h ↦ (rank_transpose X).trans h, ?_⟩
  rintro ⟨P, Q, h⟩
  have hpq : P * Q = 1 := by simpa using (h 1).symm
  have hqp : Q * P = 1 := mul_eq_one_comm.mp hpq
  have mult (A B : Matrix (Fin 2) (Fin 2) ℂ) : (A * B)ᵀ = Aᵀ * Bᵀ := by
    rw [h (A * B), h A, h B]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q P (B * Q), hqp, one_mul]
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  have he := congrFun (congrFun (mult A B) 0) 0
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_succ] at he

end MathlibExtTest.LinearAlgebra.Matrix.RankOnePreserver
