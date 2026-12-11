/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import MathlibExt.LinearAlgebra.Matrix.SylvesterCriterion

/-!
# A semidefinite conclusion from leading principal minors

The determinant of a Hermitian matrix may vanish at the last step of the leading-minor test.
Strict positivity at every earlier step makes the penultimate leading block invertible, so the
last Schur complement is a scalar with the same sign as the full determinant.

## Main results

- `Matrix.IsHermitian.posSemidef_of_pos_proper_leading_minors`: strict positivity of every proper
  nonempty leading minor and nonnegativity of the full determinant imply positive semidefiniteness.
-/

public section

namespace Matrix

open scoped ComplexOrder

-- With a single coordinate left, the Schur complement is determined by its determinant.
private lemma posSemidef_of_posDef_corner {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ) (hM : M.IsHermitian)
    (hB : M.toBlocks₁₁.PosDef) (hd : 0 ≤ M.det) : M.PosSemidef := by
  let B := M.toBlocks₁₁
  let u := M.toBlocks₁₂
  let D := M.toBlocks₂₂
  have hblocks : fromBlocks B u uᴴ D = M := by
    have he : M.toBlocks₁₂ᴴ = M.toBlocks₂₁ := by
      ext i j
      exact congrFun (congrFun hM.eq (.inr i)) (.inl j)
    rw [show uᴴ = M.toBlocks₂₁ from he, fromBlocks_toBlocks]
  let _ : Invertible B := hB.isUnit.invertible
  let S := D - uᴴ * B⁻¹ * u
  have hfactor : M.det = B.det * S.det := by
    rw [← hblocks, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  have hpos : 0 < B.det := hB.det_pos
  have hSdet : 0 ≤ S.det := by
    have hratio : S.det = M.det / B.det :=
      (eq_div_iff hpos.ne').mpr ((mul_comm _ _).trans hfactor.symm)
    rw [hratio]
    exact div_nonneg hd hpos.le
  have hS : S.PosSemidef := by
    have heq : S = diagonal (fun _ : Fin 1 ↦ S.det) := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, diagonal_apply_eq, det_fin_one]
    rw [heq]
    exact PosSemidef.diagonal (fun _ ↦ hSdet)
  rw [← hblocks]
  exact (PosDef.fromBlocks₁₁ u D hB).mpr hS

/-- **Leading-minor test allowing a zero full determinant.** Let $A$ be a complex Hermitian
$n\times n$ matrix. If the leading principal determinants of sizes $1,\ldots,n-1$ are strictly
positive and $\det A$ is nonnegative, then $A$ is positive semidefinite. For $n=1$ there are
no proper nonempty leading minors to test.

Source: posed as an exercise in S. Treil, *Linear Algebra Done Wrong* (2017), Ch. 7,
Exercise 4.5, p. 214
(https://www.math.brown.edu/streil/papers/LADW/LADW_2017-09-04.pdf), for Hermitian matrices.
The empty matrix case is derived here. -/
theorem IsHermitian.posSemidef_of_pos_proper_leading_minors {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hpos : ∀ k, 0 < k → ∀ (hk : k < n), 0 < (A.leadingPrincipalSubmatrix k hk.le).det)
    (hdet : 0 ≤ A.det) : A.PosSemidef := by
  induction n with
  | zero => exact .of_dotProduct_mulVec_nonneg hA fun x ↦ by simp [dotProduct]
  | succ n ih =>
    let B := A.leadingPrincipalSubmatrix n (Nat.le_succ n)
    have hBdet : 0 < B.det := by
      cases n with
      | zero => simp [B, det_fin_zero]
      | succ n => exact hpos _ (Nat.zero_lt_succ _) (Nat.lt_succ_self _)
    have hBsemi : B.PosSemidef := by
      apply ih (A := B) (hA.submatrix _) _ hBdet.le
      intro k hk hkn
      exact hpos k hk (hkn.trans (Nat.lt_succ_self n))
    let M := A.submatrix finSumFinEquiv finSumFinEquiv
    have hb : M.toBlocks₁₁ = B := rfl
    apply (posSemidef_submatrix_equiv finSumFinEquiv).mp
    have hB : B.PosDef := hBsemi.posDef_iff_det_ne_zero.mpr hBdet.ne'
    apply posSemidef_of_posDef_corner M (hA.submatrix _) (hb ▸ hB)
    simpa only [M, det_submatrix_equiv_self] using hdet

end Matrix
