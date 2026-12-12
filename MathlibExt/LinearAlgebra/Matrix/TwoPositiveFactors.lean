/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Products of two positive semidefinite matrices

A product of two complex positive semidefinite matrices need not be Hermitian. It does, however,
have a basis of eigenvectors with nonnegative real eigenvalues, even when both factors are
singular. The Gram matrix argument below accounts for the eigenspace at zero without inverting
either factor.
-/

namespace Matrix

open Module Submodule
open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

private abbrev EigSet (A : Matrix n n ℂ) : Set (n → ℂ) :=
  {x | ∃ r : ℝ, 0 ≤ r ∧ A *ᵥ x = (r : ℂ) • x}

private lemma diagonal_of_span (A : Matrix n n ℂ) (hs : span ℂ (EigSet A) = ⊤) :
    ∃ (S : (Matrix n n ℂ)ˣ) (d : n → ℝ), (∀ i, 0 ≤ d i) ∧
      (↑S⁻¹ : Matrix n n ℂ) * A * S.val = diagonal (fun i ↦ (d i : ℂ)) := by
  classical
  obtain ⟨s, hsub, hspan, hli⟩ := exists_linearIndependent ℂ (EigSet A)
  have htop : ⊤ ≤ span ℂ (Set.range ((↑) : s → (n → ℂ))) := by
    simpa only [Subtype.range_coe] using (hspan.trans hs).ge
  let b := Basis.mk hli htop
  let std := Pi.basisFun ℂ n
  let e := b.indexEquiv std
  let c := b.reindex e
  have hc (j) : c j ∈ EigSet A := by
    change b.reindex e j ∈ _; rw [Basis.reindex_apply]
    exact (show b (e.symm j) = (e.symm j).val from congrFun (Basis.coe_mk hli htop) _) ▸
      hsub (e.symm j).property
  choose d nonneg hd using hc
  let S : (Matrix n n ℂ)ˣ := ⟨std.toMatrix c, c.toMatrix std,
    std.toMatrix_mul_toMatrix_flip c, c.toMatrix_mul_toMatrix_flip std⟩
  have col (j) : S.val.col j = c j := funext fun i ↦ Pi.basisFun_repr ℂ n (c j) i
  have inter : A * S.val = S.val * diagonal (fun i ↦ (d i : ℂ)) := by
    ext i j; rw [mul_diagonal]
    change (A *ᵥ S.val.col j) i = S.val.col j i * _
    rw [col, hd]; exact mul_comm _ _
  exact ⟨S, d, nonneg, by rw [Matrix.mul_assoc, inter, Units.inv_mul_cancel_left]⟩

omit [DecidableEq n] in
private lemma gram_range (T : Matrix n n ℂ) :
    LinearMap.range (Tᴴ * T).mulVecLin = LinearMap.range Tᴴ.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _
  · change Tᴴ.rank ≤ (Tᴴ * T).rank; rw [rank_conjTranspose, rank_conjTranspose_mul_self]

omit [DecidableEq n] in
private lemma span_product (L Y : Matrix n n ℂ) :
    span ℂ (EigSet ((L * Lᴴ) * (Yᴴ * Y))) = ⊤ := by
  classical
  let A := (L * Lᴴ) * (Yᴴ * Y)
  let T := Y * L
  let G := Tᴴ * T
  have gram : G.PosSemidef := posSemidef_conjTranspose_mul_self T
  have fact : A = L * (Tᴴ * Y) := by simp only [A, T, conjTranspose_mul, Matrix.mul_assoc]
  have inter : A * L = L * G := by simp only [fact, G, T, Matrix.mul_assoc]
  let E := span ℂ (EigSet A)
  let U := gram.isHermitian.eigenvectorUnitary
  have eig (j) : G *ᵥ U.val.col j = (gram.isHermitian.eigenvalues j : ℂ) • U.val.col j := by
    calc G *ᵥ U.val.col j = gram.isHermitian.eigenvalues j • U.val.col j :=
           gram.isHermitian.mulVec_eigenvectorBasis j
         _ = _ := RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  have cols : LinearMap.range (L * U.val).mulVecLin ≤ E := by
    rw [range_mulVecLin]; apply span_le.mpr; rintro _ ⟨j, rfl⟩
    apply subset_span
    refine ⟨_, gram.eigenvalues_nonneg j, ?_⟩
    rw [col_mul_eq_mulVec_col, mulVec_mulVec, inter, ← mulVec_mulVec, eig, mulVec_smul]
  have images (w : n → ℂ) : L *ᵥ w ∈ E := by
    apply cols; refine ⟨U.valᴴ *ᵥ w, ?_⟩
    change (L * U.val) *ᵥ (U.valᴴ *ᵥ w) = L *ᵥ w
    rw [mulVec_mulVec, Matrix.mul_assoc, show U.val * U.valᴴ = 1 from
      Unitary.mul_star_self_of_mem U.property, Matrix.mul_one]
  apply top_unique; intro v _
  have mem : Tᴴ *ᵥ (Y *ᵥ v) ∈ LinearMap.range G.mulVecLin := by
    rw [show G = Tᴴ * T from rfl, gram_range]; exact ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := mem
  change G *ᵥ w = Tᴴ *ᵥ (Y *ᵥ v) at hw
  have k : A *ᵥ (v - L *ᵥ w) = 0 := by
    rw [mulVec_sub, sub_eq_zero]
    calc A *ᵥ v = L *ᵥ (Tᴴ *ᵥ (Y *ᵥ v)) := by simp only [fact, mulVec_mulVec]
         _ = L *ᵥ (G *ᵥ w) := congrArg (L *ᵥ ·) hw.symm
         _ = A *ᵥ (L *ᵥ w) := by rw [mulVec_mulVec, mulVec_mulVec, inter]
  have kernel : v - L *ᵥ w ∈ E := subset_span (show v - L *ᵥ w ∈ EigSet A from
    ⟨0, le_rfl, by simpa using k⟩)
  simpa using E.add_mem kernel (images w)

/-- **Products of two positive semidefinite matrices.** A complex square matrix $A$ of finite
size is a product $PQ$ of two positive semidefinite Hermitian matrices if and only if $A$ is
similar over the complex numbers to a diagonal matrix with nonnegative real diagonal entries.
Equivalently, $A$ is diagonalizable with nonnegative real eigenvalues. Both factors may be
singular; nonnegative eigenvalues without diagonalizability do not suffice.

Source: J. Cui, C.-K. Li and N.-S. Sze, *Products of positive semi-definite matrices*, Linear
Algebra Appl. 528 (2017), 17–24, [DOI](https://doi.org/10.1016/j.laa.2015.09.045); read in
[arXiv:1506.08962v2](https://arxiv.org/pdf/1506.08962v2#page=5), Proposition 3.1(a),(c), p. 5,
attributing the equivalence to P.-Y. Wu [3, Theorem 2.2] (not read). -/
public theorem exists_posSemidef_factors_iff (A : Matrix n n ℂ) :
    (∃ P Q : Matrix n n ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ A = P * Q) ↔
      ∃ (S : (Matrix n n ℂ)ˣ) (d : n → ℝ), (∀ i, 0 ≤ d i) ∧
        (↑S⁻¹ : Matrix n n ℂ) * A * S.val = diagonal (fun i ↦ (d i : ℂ)) := by
  constructor
  · rintro ⟨P, Q, hp, hq, rfl⟩
    obtain ⟨L, rfl⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hp.nonneg
    obtain ⟨Y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hq.nonneg
    exact diagonal_of_span _ (span_product L Y)
  · rintro ⟨S, d, hd, eq⟩
    let D := diagonal (fun i ↦ (d i : ℂ))
    let R : Matrix n n ℂ := ↑S⁻¹
    have pos : D.PosSemidef := PosSemidef.diagonal fun i ↦ Complex.zero_le_real.mpr (hd i)
    have inv : S.valᴴ * Rᴴ = 1 := by rw [← conjTranspose_mul]; simp [R]
    refine ⟨S.val * S.valᴴ, Rᴴ * D * R, posSemidef_self_mul_conjTranspose _,
      pos.conjTranspose_mul_mul_same R, ?_⟩
    have back : A = S.val * D * R := by
      simp only [D, ← eq, R, Matrix.mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv,
        Matrix.mul_one]
    rw [back]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S.valᴴ, inv, Matrix.one_mul]

end Matrix
