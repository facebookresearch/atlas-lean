/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.HermitianBlockFourIsometries
import Mathlib.Analysis.Matrix.Order
import MathlibExt.LinearAlgebra.Matrix.RankAddGeneral

open Matrix Finset MathlibExt.LinearAlgebra.Matrix.PartialTrace
open scoped ComplexOrder Kronecker

namespace HermitianBlockFourIsometriesTest

private abbrev Sq (α : Type*) := Matrix α α ℂ
private abbrev Small := Fin 2 × Fin 2
private abbrev Large := Fin 2 × (Fin 3 × Fin 2)
private noncomputable def P : Sq (Fin 2) := diagonal ![1, 0]
private def c : Matrix (Fin 3) (Fin 1) ℂ := of fun _ _ ↦ 1
private noncomputable def H := (c * cᴴ) ⊗ₖ P

-- All nine blocks, including the off-diagonal ones, are the same nonzero projection P.
-- The partial trace is 3P, not invertible. The four isometries have shape 12-by-4.
example : (partialTraceLeft H).det = 0 ∧ (partialTraceLeft H) 0 0 = 3 ∧
    ∃ V : Fin 4 → Matrix Large Small ℂ, (∀ j, (V j)ᴴ * V j = 1) ∧
      (1 : Sq (Fin 2)) ⊗ₖ H = (1 / 4 : ℂ) • ∑ j, V j * ((1 : Sq (Fin 2)) ⊗ₖ ((3 : ℂ) • P)) *
        (V j)ᴴ := by
  have hp : P.PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num
  have hH : H.PosSemidef := (posSemidef_self_mul_conjTranspose c).kronecker hp
  have he (s t : Fin 3) : H.submatrix (Prod.mk s) (Prod.mk t) = P := by
    ext i j
    simp [H, c, submatrix_apply, Matrix.mul_apply]
  have hΔ : partialTraceLeft H = (3 : ℂ) • P := by
    rw [H, partialTraceLeft_kronecker]
    congr 1
    simp [Matrix.trace, Matrix.diag, c, Matrix.mul_apply]
  rw [hΔ]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [P, det_fin_two, diagonal_apply, Matrix.smul_apply]
  · norm_num [P, Matrix.smul_apply]
  · have h := hH.exists_four_isometries_of_hermitian_blocks (Or.inl rfl)
      (fun s t ↦ (he s t) ▸ hp.isHermitian)
    simpa only [hΔ] using h

-- For four scalar block rows H = I₄, the doubled identity is the sum of four rank-two
-- projections. Replacing four terms by three such outer products cannot give rank eight.
private abbrev Out := Fin 2 × (Fin 4 × Fin 1)
private abbrev In := Fin 2 × Fin 1

example : (∃ V : Fin 4 → Matrix Out In ℂ, (∀ j, (V j)ᴴ * V j = 1) ∧
    (1 : Sq Out) = ∑ j, V j * (V j)ᴴ) ∧
    ¬ ∃ X Y Z : Matrix Out In ℂ, (1 : Sq Out) = X * Xᴴ + Y * Yᴴ + Z * Zᴴ := by
  let A : Sq (Fin 4 × Fin 1) := 1
  have hp : A.PosSemidef := PosSemidef.one
  have hb (s t : Fin 4) : (A.submatrix (Prod.mk s) (Prod.mk t)).IsHermitian := by
    ext i j
    by_cases h : s = t <;> simp [A, submatrix_apply, conjTranspose_apply, Prod.mk.injEq, h,
      Subsingleton.elim i j]
  obtain ⟨V, hv, he⟩ := hp.exists_four_isometries_of_hermitian_blocks (Or.inr rfl) hb
  refine ⟨⟨V, hv, ?_⟩, ?_⟩
  · simpa [A, partialTraceLeft_one, kronecker_smul, one_kronecker_one, Matrix.mul_smul,
      Matrix.smul_mul, ← Finset.smul_sum, smul_smul] using he
  · rintro ⟨X, Y, Z, hz⟩
    have bound (T : Matrix Out In ℂ) : (T * Tᴴ).rank ≤ 2 :=
      (rank_mul_le_left T Tᴴ).trans (by simpa [In] using rank_le_card_width T)
    have h₁ := rank_add_le (X * Xᴴ) (Y * Yᴴ)
    have h₂ := rank_add_le (X * Xᴴ + Y * Yᴴ) (Z * Zᴴ)
    rw [← hz, rank_one] at h₂
    simp only [Out, Fintype.card_prod, Fintype.card_fin] at h₂
    have hx := bound X
    have hy := bound Y
    have hz' := bound Z
    omega

end HermitianBlockFourIsometriesTest
