/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Tactic.NoncommRing

/-! # The real Cholesky factorization

A real positive definite matrix has a unique upper triangular factor with positive
diagonal entries in its Gram factorization. Conversely, the Gram matrix of an upper
triangular matrix with nonzero diagonal entries is positive definite.

Existence uses the LDL decomposition and square roots of its positive diagonal
entries. Uniqueness follows because the quotient of two such factors is both upper
triangular and orthogonal, with positive diagonal entries.

References: R. van de Geijn and M. Myers, *Advanced Linear Algebra: Foundations to
Frontiers*, Theorem 5.4.2.1; T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical
Computation*, Theorem 2.9.3. -/

@[expose] public section

namespace Matrix

variable {n : ℕ}

private lemma det_isUnit_of_upperTriangular {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangular) (hd : ∀ i, R i i ≠ 0) : IsUnit R.det :=
  isUnit_iff_ne_zero.mpr (hR.det_ne_zero_iff.mpr hd)

/-- **Positive definiteness of a triangular Gram matrix.** If the real square matrix `R`
is upper triangular and every diagonal entry of `R` is nonzero, its Gram matrix
$R^{\mathsf T}R$ is positive definite. In particular, the hypothesis does not require
positive diagonal entries. -/
lemma posDef_transpose_mul_of_isUpperTriangular {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangular) (hd : ∀ i, R i i ≠ 0) : (Rᵀ * R).PosDef := by
  have hu : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).2 (det_isUnit_of_upperTriangular hR hd)
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, mul_one] using
    (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := 1) hu).mpr Matrix.PosDef.one

private lemma cholesky_exists (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧ Rᵀ * R = A := by
  let L := LDL.lower hA
  let d := LDL.diagEntries hA
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal (fun i => Real.sqrt (d i))
  have hdiag : (LDL.diag hA).PosDef := by
    rw [LDL.diag_eq_lowerInv_conj, ← star_eq_conjTranspose]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_of_invertible _)).mpr hA
  have hd (i : Fin n) : 0 < d i := by
    simpa only [LDL.diag, diagonal_apply_eq, d] using (hdiag.diag_pos (i := i))
  have hD : D * D = LDL.diag hA := by
    change diagonal (fun i => Real.sqrt (d i)) * diagonal (fun i => Real.sqrt (d i)) = _
    rw [diagonal_mul_diagonal, LDL.diag]
    apply congrArg diagonal
    funext i
    exact Real.mul_self_sqrt (hd i).le
  have hDt : Dᵀ = D := diagonal_transpose _
  let T := D * Lᵀ
  have hT : T.IsUpperTriangular :=
    (blockTriangular_diagonal _).mul (LDL.isLowerTriangular_lower hA).transpose
  have hgram : Tᵀ * T = A := by
    change (D * Lᵀ)ᵀ * (D * Lᵀ) = A
    rw [transpose_mul, transpose_transpose, hDt]
    calc
      _ = L * (D * D) * Lᵀ := by noncomm_ring
      _ = A := by
        rw [hD]
        simpa only [conjTranspose_eq_transpose_of_trivial, L] using LDL.lower_conj_diag hA
  have ht : T.det ≠ 0 := by
    intro h
    have he : A.det = 0 := by rw [← hgram, det_mul, h, mul_zero]
    exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)) he
  have ht₀ := hT.det_ne_zero_iff.mp ht
  let s : Fin n → ℝ := fun i => if 0 < T i i then 1 else -1
  let E := diagonal s
  have hs : (fun i => s i * s i) = fun _ : Fin n => (1 : ℝ) := by
    funext i
    by_cases hi : 0 < T i i <;> simp [s, hi]
  have hE : Eᵀ * E = 1 := by
    change (diagonal s)ᵀ * diagonal s = 1
    rw [diagonal_transpose, diagonal_mul_diagonal, hs, diagonal_one]
  refine ⟨E * T, (blockTriangular_diagonal _).mul hT, ?_, ?_⟩
  · intro i
    change 0 < (diagonal s * T) i i
    rw [diagonal_mul]
    by_cases hi : 0 < T i i
    · simp [s, hi]
    · have hneg : T i i < 0 := lt_of_le_of_ne (le_of_not_gt hi) (ht₀ i)
      simpa [s, hi] using neg_pos.mpr hneg
  · rw [transpose_mul]
    calc
      _ = Tᵀ * (Eᵀ * E) * T := by noncomm_ring
      _ = A := by rw [hE, Matrix.mul_one, hgram]

private lemma cholesky_unique {R S : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangular) (hRdiag : ∀ i, 0 < R i i)
    (hS : S.IsUpperTriangular) (hSdiag : ∀ i, 0 < S i i)
    (hgram : Sᵀ * S = Rᵀ * R) : S = R := by
  have hu := det_isUnit_of_upperTriangular hR (fun i => (hRdiag i).ne')
  let instR : Invertible R := invertibleOfIsUnitDet R hu
  let Q := S * R⁻¹
  have hQ : Q.IsUpperTriangular := hS.mul (blockTriangular_inv_of_blockTriangular hR)
  have hr : R * R⁻¹ = 1 := mul_nonsing_inv R hu
  have hQtQ : Qᵀ * Q = 1 := by
    change (S * R⁻¹)ᵀ * (S * R⁻¹) = 1
    rw [transpose_mul]
    calc
      _ = R⁻¹ᵀ * (Sᵀ * S) * R⁻¹ := by noncomm_ring
      _ = (R * R⁻¹)ᵀ * (R * R⁻¹) := by rw [hgram, transpose_mul]; noncomm_ring
      _ = 1 := by rw [hr, transpose_one, Matrix.one_mul]
  have huQ : IsUnit Q.det := by
    refine isUnit_iff_ne_zero.mpr fun h => ?_
    have hh := congrArg Matrix.det hQtQ
    rw [det_mul, h, mul_zero, det_one] at hh
    exact zero_ne_one hh
  let instQ : Invertible Q := invertibleOfIsUnitDet Q huQ
  have hQt : Qᵀ.IsUpperTriangular := by
    rw [← inv_eq_left_inv hQtQ]
    exact blockTriangular_inv_of_blockTriangular hQ
  have hdiag : diagonal Q.diag = Q := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [diagonal_apply_ne _ hij.ne]
      exact (hQt hij).symm
    · rw [diagonal_apply_eq]; rfl
    · rw [diagonal_apply_ne _ hji.ne.symm]
      exact (hQ hji).symm
  have hQR : Q * R = S := by
    change (S * R⁻¹) * R = S
    rw [Matrix.mul_assoc, nonsing_inv_mul R hu, Matrix.mul_one]
  have hq (i : Fin n) : Q i i = 1 := by
    have ham : Q i i * R i i = S i i := by
      conv_rhs => rw [← hQR, ← hdiag, diagonal_mul]
      rfl
    have hpos : 0 < Q i i := (mul_pos_iff_of_pos_right (hRdiag i)).mp (by rw [ham]; exact hSdiag i)
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hQtQ
    rw [← hdiag, diagonal_transpose, diagonal_mul_diagonal] at hh
    exact (sq_eq_sq₀ hpos.le zero_le_one).mp (by simpa [pow_two] using hh)
  rw [← hQR, ← hdiag, show Q.diag = (fun _ => (1 : ℝ)) from funext hq,
    diagonal_one, Matrix.one_mul]

/-- **Existence and uniqueness of the real Cholesky factorization.** Let $A$ be a real
$n \times n$ matrix. If $A$ is positive definite, that is, symmetric with $x^{\mathsf T}Ax > 0$
for every nonzero $x \in \mathbb{R}^n$, then exactly one real upper triangular $n \times n$
matrix $R$ with positive diagonal entries satisfies $R^{\mathsf T}R = A$. Conversely, for every
real upper triangular $n \times n$ matrix $T$ with nonzero diagonal entries, the matrix
$T^{\mathsf T}T$ is positive definite.

Existence and uniqueness: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, 7.63
(p. 267), stated there over $\mathbb{R}$ and $\mathbb{C}$; existence also T. A. Driscoll and
R. J. Braun, *Fundamentals of Numerical Computation*, Theorem 2.9.3. The converse is derived
here. -/
lemma cholesky_factorization (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.PosDef → ∃! R : Matrix (Fin n) (Fin n) ℝ,
      R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧ Rᵀ * R = A) ∧
    (∀ T : Matrix (Fin n) (Fin n) ℝ, T.IsUpperTriangular → (∀ i, T i i ≠ 0) → (Tᵀ * T).PosDef) := by
  refine ⟨fun hA => ?_, fun _ => posDef_transpose_mul_of_isUpperTriangular⟩
  obtain ⟨R, hR, hRdiag, hRA⟩ := cholesky_exists A hA
  exact ⟨R, ⟨hR, hRdiag, hRA⟩, fun S ⟨hS, hSdiag, hSA⟩ =>
    cholesky_unique hR hRdiag hS hSdiag (hSA.trans hRA.symm)⟩

end Matrix
