/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Norm
import MathlibExt.LinearAlgebra.Matrix.ComplexSVD
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Autonne–Takagi factorization

Starting from an ordered SVD, the mismatch of the two unitary factors is itself unitary. It has
a square root that transfers across the singular-value diagonal in the same way as its square.
This works on repeated and zero singular values without dividing by any singular value.
-/

public section

open scoped Matrix
open Polynomial

namespace Matrix

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private lemma cancel_pair {a b : M} (h : a * b = 1) (Z : M) : a * (b * Z) = Z := by
  rw [← mul_assoc, h, one_mul]

private lemma transpose_pair {a b : M} (h : a * b = 1) : bᵀ * aᵀ = 1 := by
  rw [← transpose_mul, h, transpose_one]

-- Apply one choice of scalar square root to each distinct eigenvalue. The same choice on equal
-- eigenvalues is what makes the square root satisfy the transpose relation, even at multiplicities.
private lemma exists_unitary_root_intertwining (W D : M) (hw : W ∈ unitaryGroup (Fin n) ℂ)
    (hint : W * D = D * Wᵀ) :
    ∃ K : unitaryGroup (Fin n) ℂ, K.val * K.val = W ∧ K.val * D = D * K.valᵀ := by
  obtain ⟨P, hp, d, hd⟩ := exists_unitary_diagonal_of_isStarNormal (isStarNormal_of_mem_unitary hw)
  let Q := star P
  have hpq : P * Q = 1 := mem_unitaryGroup_iff.mp hp
  have hqp : Q * P = 1 := mem_unitaryGroup_iff'.mp hp
  change Q * W * P = diagonal d at hd
  have hW : P * diagonal d * Q = W := by
    rw [← hd]; simp only [mul_assoc, cancel_pair hpq, hpq, mul_one]
  have hdunit : diagonal d ∈ unitary M := hd ▸ mul_mem (mul_mem (Unitary.star_mem hp) hw) hp
  let f (z : ℂ) := (IsAlgClosed.exists_pow_nat_eq z (n := 2) (by decide)).choose
  have hf (z : ℂ) : f z * f z = z := by
    simpa [f, pow_two] using (IsAlgClosed.exists_pow_nat_eq z (n := 2) (by decide)).choose_spec
  let S := diagonal (fun i => f (d i))
  have hsq : S * S = diagonal d := by simp [S, diagonal_mul_diagonal, hf]
  have hs : S ∈ unitaryGroup (Fin n) ℂ := by
    change diagonal _ ∈ unitary _
    rw [diagonal_mem_unitary, Pi.mem_unitary_iff]
    intro i
    have hi := Pi.mem_unitary_iff.mp (diagonal_mem_unitary.mp hdunit) i
    have h : ‖f (d i)‖ * ‖f (d i)‖ = 1 := by
      rw [← norm_mul, hf]; exact CStarRing.norm_of_mem_unitary hi
    have he : f (d i) * star (f (d i)) = 1 := by
      change f (d i) * (starRingEnd ℂ) (f (d i)) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_two, h, Complex.ofReal_one]
    exact ⟨(mul_comm ..).trans he, he⟩
  have hqtpt : Qᵀ * Pᵀ = 1 := transpose_pair hpq
  have hptqt : Pᵀ * Qᵀ = 1 := transpose_pair hqp
  let Y := Q * D * Qᵀ
  have hY : diagonal d * Y = Y * diagonal d := by
    have hh := congrArg (fun Z : M => Q * Z * Qᵀ) hint
    rw [← hW] at hh
    simpa only [Y, transpose_mul, diagonal_transpose, mul_assoc, cancel_pair hqp, hptqt,
      mul_one] using hh
  have hSY : S * Y = Y * S := by
    ext i j
    have he := congrArg (fun Z : M => Z i j) hY
    simp only [diagonal_mul, mul_diagonal] at he
    simp only [S, diagonal_mul, mul_diagonal]
    by_cases h : Y i j = 0
    · simp [h]
    · have eqd : d i = d j := mul_right_cancel₀ h (he.trans (mul_comm ..))
      rw [eqd, mul_comm]
  let K := P * S * Q
  refine ⟨⟨K, mul_mem (mul_mem hp hs) (Unitary.star_mem hp)⟩, ?_, ?_⟩
  · change (P * S * Q) * (P * S * Q) = W
    rw [← hW, ← hsq]; simp only [mul_assoc, cancel_pair hqp]
  · change K * D = D * Kᵀ
    have hh := congrArg (fun Z : M => P * Z * Pᵀ) hSY
    simpa only [K, Y, S, mul_assoc, cancel_pair hpq, hqtpt, mul_one, transpose_mul,
      diagonal_transpose] using hh

-- Recognize the diagonal supplied by the ordered complex SVD as the singular-value function,
-- not just as a decreasing list of nonnegative numbers. Characteristic roots retain multiplicity.
private lemma singularValue_of_ordered_svd {A U V : M} (hu : U ∈ unitaryGroup (Fin n) ℂ)
    (hv : V ∈ unitaryGroup (Fin n) ℂ) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (ho : Antitone s)
    (h : A = U * diagonal (fun i => (s i : ℂ)) * star V) (i : Fin n) :
    A.toEuclideanLin.singularValues i = s i := by
  let T := A.toEuclideanLin
  let G := T.adjoint ∘ₗ T
  let t (j : Fin n) : ℝ := s j ^ 2
  have hG : G.charpoly = (diagonal fun j => (t j : ℂ)).charpoly := by
    have hg : (star A * A).charpoly = (diagonal fun j => (t j : ℂ)).charpoly := by
      let D := diagonal (fun j => (s j : ℂ))
      have hD : star D = D := by simp [D, star_eq_conjTranspose, diagonal_conjTranspose]
      have hD2 : D * D = diagonal (fun j => (t j : ℂ)) := by
        simp [D, t, diagonal_mul_diagonal, pow_two]
      change A = U * D * star V at h
      have heq : star A * A = V * (D * D) * star V := by
        rw [h]
        simp only [star_mul, star_star, hD, mul_assoc, cancel_pair (mem_unitaryGroup_iff'.mp hu)]
      rw [heq, charpoly_mul_comm, ← mul_assoc (star V) V, mem_unitaryGroup_iff'.mp hv, one_mul, hD2]
    have he : G = (star A * A).toEuclideanLin := by
      change A.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin = _
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      exact (Matrix.toLpLin_mul_same 2 (star A) A).symm
    rw [he, toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]; exact hg
  have hroots : G.charpoly.roots = Finset.univ.val.map (fun j => (t j : ℂ)) := by
    rw [hG, charpoly_diagonal, Polynomial.roots_prod _ _
      (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]; simp
  have hvals := T.isSymmetric_adjoint_comp_self.roots_charpoly_eq_eigenvalues
    finrank_euclideanSpace_fin
  have eqs := congrArg (Multiset.map Complex.re) (hvals.symm.trans hroots)
  simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
    Complex.ofReal_re] at eqs
  have ht : Antitone t := fun _ _ hij => pow_le_pow_left₀ (hs _) (ho hij) _
  have eg := List.ofFn_inj.mp ((Multiset.coe_eq_coe.mp eqs).eq_of_sortedGE
    (T.isSymmetric_adjoint_comp_self.eigenvalues_antitone finrank_euclideanSpace_fin).sortedGE_ofFn
    ht.sortedGE_ofFn)
  have hi := T.sq_singularValues_fin finrank_euclideanSpace_fin i
  rw [congrFun eg i] at hi
  exact (sq_eq_sq₀ (T.singularValues_nonneg i) (hs i)).mp hi

/-- **Autonne–Takagi factorization of a complex symmetric matrix.** If $A^{\mathsf T}=A$, some
unitary $U$ satisfies $A=U\operatorname{diag}(\sigma_1,\ldots,\sigma_n)U^{\mathsf T}$, where
the diagonal consists of the singular values of $A$ in nonincreasing order, including zeros and
repeated values. The right factor is the transpose of $U$, not its conjugate transpose.

Source: L. Dieci, A. Papini and A. Pugliese, *Takagi Factorization of Matrices Depending on
Parameters and Locating Degeneracies of Singular Values*, SIAM J. Matrix Anal. Appl. 43 (2022),
1148–1161 (https://doi.org/10.1137/21M1456273), read in arXiv:2110.15918v1, §1, Lemma 1.1,
existence part, pp. 1–2 (https://arxiv.org/pdf/2110.15918v1). The empty-matrix case is derived
here. -/
theorem exists_autonne_takagi (A : M) (h : A.IsSymm) :
    ∃ U : unitaryGroup (Fin n) ℂ, A = U.val * diagonal
      (fun i : Fin n => (A.toEuclideanLin.singularValues i : ℂ)) * U.valᵀ := by
  obtain ⟨U, V, s, hs, ho, _, hsvd⟩ := exists_unitaryGroup_rectangularDiagonal_antitone n n A
  let D := diagonal fun i => (s i : ℂ)
  have hD : Matrix.of (fun i j : Fin n => if i.val = j.val then (s j : ℂ) else 0) = D := by
    ext i j; by_cases hij : i = j
    · subst j; simp [D]
    · simp [D, hij, Fin.val_ne_of_ne hij]
  rw [hD] at hsvd
  let X := V.valᵀ
  let W := X * U.val
  have hX : X ∈ unitaryGroup (Fin n) ℂ := transpose_mem_unitaryGroup_iff.mpr V.2
  have hX1 : star X * X = 1 := mem_unitaryGroup_iff'.mp hX
  have hwd : W * D = X * A * V.val := by
    rw [hsvd]; simp only [W, mul_assoc, mem_unitaryGroup_iff'.mp V.2, mul_one]
  have hsym : W * D = D * Wᵀ := by
    have ht := congrArg Matrix.transpose hwd
    change (W * D)ᵀ = (X * A * V.val)ᵀ at ht
    rw [transpose_mul, show Dᵀ = D from diagonal_transpose _] at ht
    rw [hwd, ht]; simp [X, transpose_mul, h.eq, mul_assoc]
  obtain ⟨K, hK, hint⟩ := exists_unitary_root_intertwining W D (mul_mem hX U.2) hsym
  let F := star X * K.val
  refine ⟨⟨F, mul_mem (Unitary.star_mem hX) K.2⟩, ?_⟩
  have hσ (i : Fin n) := singularValue_of_ordered_svd U.2 V.2 s hs ho hsvd i
  simp_rw [hσ]
  change A = (star X * K.val) * D * (star X * K.val)ᵀ
  have hKD : K.val * D * K.valᵀ = W * D := by rw [mul_assoc, ← hint, ← mul_assoc, hK]
  have hXT : (star X)ᵀ = star V.val := rfl
  calc A = U.val * D * star V.val := hsvd
    _ = star X * (W * D) * (star X)ᵀ := by
      simp only [W, hXT, mul_assoc, cancel_pair hX1]
    _ = _ := by rw [← hKD, transpose_mul]; simp only [mul_assoc]

end Matrix
