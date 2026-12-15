/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! # Uniqueness and existence of normalized square QR factorizations -/

@[expose] public section

namespace Matrix

open InnerProductSpace Module Finset
open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

-- The coordinate of a column along its own normalized residual is the residual norm.
private theorem gramSchmidtNormed_diag {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (f : Fin n → E) (hf : LinearIndependent 𝕜 f) (j : Fin n) :
    0 < inner 𝕜 (gramSchmidtNormed 𝕜 f j) (f j) := by
  have hnorm : 0 < ‖gramSchmidt 𝕜 f j‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero j hf)
  have h : inner 𝕜 (gramSchmidt 𝕜 f j) (f j) = (‖gramSchmidt 𝕜 f j‖ : 𝕜) ^ 2 := by
    conv_lhs => rw [gramSchmidt_def'' 𝕜 f j]
    rw [inner_add_right, inner_sum, inner_self_eq_norm_sq_to_K, add_eq_left]
    exact sum_eq_zero fun i hi => by
      rw [inner_smul_right, gramSchmidt_orthogonal 𝕜 f (mem_Iio.mp hi).ne', mul_zero]
  rw [gramSchmidtNormed, inner_smul_left, RCLike.conj_inv, RCLike.conj_ofReal, h]
  have hc : 0 < (‖gramSchmidt 𝕜 f j‖ : 𝕜) := RCLike.ofReal_pos.mpr hnorm
  rw [pow_two]
  exact mul_pos (inv_pos.mpr hc) (mul_pos hc hc)

-- A triangular unitary change between two normalized factors must be diagonal.
private theorem unique_qr_factors {Q P : unitaryGroup (Fin n) 𝕜} {R S : Matrix (Fin n) (Fin n) 𝕜}
    (hR : R.IsUpperTriangular) (hr : ∀ i, 0 < R i i)
    (hS : S.IsUpperTriangular) (hs : ∀ i, 0 < S i i)
    (h : Q.val * R = P.val * S) : Q = P ∧ R = S := by
  let W := P⁻¹ * Q
  have hWR : W.val * R = S := by
    change P⁻¹.val * Q.val * R = S
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc]
    simp
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr (hR.det_ne_zero_iff.mpr fun i => (hr i).ne')
  let _ := invertibleOfIsUnitDet R hu
  have hW : W.val.IsUpperTriangular := by
    have hW' : W.val = S * R⁻¹ := by rw [← hWR, Matrix.mul_assoc, mul_nonsing_inv R hu, mul_one]
    rw [hW']
    exact hS.mul (blockTriangular_inv_of_blockTriangular hR)
  have hWW : W.valᴴ * W.val = 1 := mem_unitaryGroup_iff'.mp W.property
  let _ := invertibleOfLeftInverse _ _ hWW
  have hWt : W.valᴴ.IsUpperTriangular :=
    inv_eq_left_inv hWW ▸ blockTriangular_inv_of_blockTriangular hW
  have hdiag : diagonal W.val.diag = W.val := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [diagonal_apply_ne _ hij.ne]
      symm
      exact star_eq_zero.mp (hWt hij)
    · simp
    · rw [diagonal_apply_ne _ hji.ne.symm, hW hji]
  have hone (i : Fin n) : W.val i i = 1 := by
    have hmul : W.val i i * R i i = S i i := by
      rw [← hWR, ← hdiag, diagonal_mul]; simp
    have hp : 0 < W.val i i := (mul_pos_iff_of_pos_right (hr i)).mp (hmul ▸ hs i)
    have hself := congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 => M i i) hWW
    rw [← hdiag, diagonal_conjTranspose, diagonal_mul_diagonal] at hself
    have hsq : star (W.val i i) * W.val i i = 1 := by simpa using hself
    rw [(IsSelfAdjoint.of_nonneg hp.le).star_eq] at hsq
    exact (mul_self_eq_one_iff.mp hsq).resolve_right
      (ne_of_gt (lt_trans (neg_lt_zero.mpr zero_lt_one) hp))
  have hw : W.val = 1 := by
    rw [← hdiag, show W.val.diag = fun _ => (1 : 𝕜) from funext hone, diagonal_one]
  have hunit : P⁻¹ * Q = 1 := Subtype.ext hw
  exact ⟨(inv_mul_eq_one.mp hunit).symm, by simpa [hw] using hWR⟩

/-- **Normalized QR factorization.** Let $A$ be an $n\times n$ matrix over $\mathbb R$ or
$\mathbb C$ with independent columns, allowing $n=0$. There is a unique pair $(Q,R)$ with
$A=QR$, where $Q$ is unitary and $R$ is upper triangular with positive real diagonal entries.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, [§7D, Theorem 7.58, p.
264](https://linear.axler.net/LADR4e.pdf#page=278), for existence and uniqueness at positive
matrix size under the chapter assumptions (p. 227). The empty-matrix case is derived here. -/
theorem existsUnique_unitary_mul_upperTriangular (A : Matrix (Fin n) (Fin n) 𝕜)
    (hA : LinearIndependent 𝕜 A.col) :
    ∃! p : unitaryGroup (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜,
      p.2.IsUpperTriangular ∧ (∀ j, 0 < p.2 j j) ∧ A = p.1.val * p.2 := by
  let f : Fin n → EuclideanSpace 𝕜 (Fin n) := fun j => WithLp.toLp 2 (A.col j)
  have hf : LinearIndependent 𝕜 f := hA.map' (WithLp.linearEquiv 2 𝕜 _).symm.toLinearMap
    (WithLp.linearEquiv 2 𝕜 _).symm.ker
  let b := EuclideanSpace.basisFun (Fin n) 𝕜
  have hd : finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = Fintype.card (Fin n) := by simp
  let e := gramSchmidtOrthonormalBasis hd f
  let Q : unitaryGroup (Fin n) 𝕜 :=
    ⟨b.toBasis.toMatrix e, b.toMatrix_orthonormalBasis_mem_unitary e⟩
  let R := e.toBasis.toMatrix f
  have hR : R.IsUpperTriangular := gramSchmidtOrthonormalBasis_inv_isUpperTriangular hd f
  have hr (i : Fin n) : 0 < R i i := by
    change 0 < e.repr (f i) i
    rw [OrthonormalBasis.repr_apply_apply]
    have hn : gramSchmidtNormed 𝕜 f i ≠ 0 := (gramSchmidtNormed_orthonormal hf).ne_zero i
    rw [show e i = gramSchmidtNormed 𝕜 f i from gramSchmidtOrthonormalBasis_apply hd hn]
    exact gramSchmidtNormed_diag f hf i
  have heq : A = Q.val * R := by
    change A = b.toBasis.toMatrix e.toBasis * e.toBasis.toMatrix f
    rw [Basis.toMatrix_mul_toMatrix]
    rfl
  refine ⟨(Q, R), ⟨hR, hr, heq⟩, ?_⟩
  rintro ⟨P, S⟩ ⟨hS, hs, hPS⟩
  obtain ⟨hQ, hR'⟩ := unique_qr_factors hS hs hR hr (hPS.symm.trans heq)
  exact Prod.ext hQ hR'

end Matrix
