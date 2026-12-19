/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Algebra.Order.Star.Real
import MathlibExt.LinearAlgebra.Matrix.Compound

/-!
# A determinant minimum from an ordered symplectic diagonalization

In Williamson coordinates, Cauchy–Binet expresses the determinant of a compression as a
sum of squared minors. The products of the selected row weights have a common lower bound,
and the symplectic frame condition supplies the unit lower bound on the sum of those squares.
-/

@[expose] public section

open Finset Set.powersetCard

namespace Matrix
namespace SymplecticDet

private abbrev Idx (n : ℕ) := Fin n ⊕ Fin n
private abbrev Frame (n k : ℕ) := Matrix (Idx n) (Idx k) ℝ
private abbrev form (n : ℕ) := J (Fin n) ℝ
private abbrev weight {n : ℕ} (d : Fin n → ℝ) := diagonal (Sum.elim d d)

-- Interleave the two halves, so the diagonal reads d₁, d₁, d₂, d₂, ... in increasing order.
private def tags (n : ℕ) : Fin n × Fin 2 ≃ Idx n where
  toFun p := if p.2 = 0 then .inl p.1 else .inr p.1
  invFun := Sum.elim (fun i ↦ (i, 0)) (fun i ↦ (i, 1))
  left_inv := by rintro ⟨i, j⟩; fin_cases j <;> rfl
  right_inv := by rintro (i | i) <;> rfl

private def interlace (n : ℕ) : Fin (n * 2) ≃ Idx n := finProdFinEquiv.symm.trans (tags n)

private lemma paired {n : ℕ} (d : Fin n → ℝ) (i : Fin (n * 2)) :
    Sum.elim d d (interlace n i) = d i.divNat := by
  change Sum.elim d d (if i.modNat = (0 : Fin 2) then .inl i.divNat else .inr i.divNat) = _
  split <;> rfl

private lemma paired_prod {n k : ℕ} (hk : k ≤ n) (d : Fin n → ℝ) :
    (∏ j : Fin (k * 2), d (j.divNat.castLE hk)) = ∏ i : Fin k, d (i.castLE hk) ^ 2 := by
  rw [← (finProdFinEquiv (m := k) (n := 2)).prod_comp]
  have hv (i : Fin k × Fin 2) : (finProdFinEquiv i).divNat = i.1 :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply i)
  simp_rw [hv]
  rw [Fintype.prod_prod_type]
  simp [pow_two]

private lemma index_le_image {a b : ℕ} (e : Fin a ↪o Fin b) (j : Fin a) : j.val ≤ (e j).val := by
  cases a with
  | zero => exact Fin.elim0 j
  | succ a =>
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j h =>
      have h' : (e j.castSucc).val < (e j.succ).val := e.strictMono Fin.castSucc_lt_succ
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h h')

private lemma minor_product {n k : ℕ} (hk : k ≤ n) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hm : Monotone d) (e : Fin (k * 2) ↪o Fin (n * 2)) :
    (∏ i : Fin k, d (i.castLE hk) ^ 2) ≤ ∏ j, d (e j).divNat := by
  rw [← paired_prod hk]
  apply prod_le_prod₀ (fun i _ ↦ hd _)
  intro i _
  apply hm
  change i.val / 2 ≤ (e i).val / 2
  exact Nat.div_le_div_right (index_le_image e i)

private lemma gram {m l : ℕ} (X : Matrix (Fin m) (Fin l) ℝ) :
    (Xᵀ * X).det = ∑ s : Set.powersetCard (Fin m) l,
      (X.submatrix (ofFinEmbEquiv.symm s) id).det ^ 2 := by
  rw [det_mul_eq_sum_minors]
  apply sum_congr rfl
  intro s _
  rw [show (Xᵀ.submatrix id (ofFinEmbEquiv.symm s)).det = _ from
    det_transpose (X.submatrix (ofFinEmbEquiv.symm s) id), pow_two]

-- Bound twice each mixed minor product by the sum of the two squares.
private lemma mixed {m l : ℕ} (X Y : Matrix (Fin m) (Fin l) ℝ) :
    2 * (Xᵀ * Y).det ≤ (Xᵀ * X).det + (Yᵀ * Y).det := by
  rw [gram, gram, det_mul_eq_sum_minors, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [show (Xᵀ.submatrix id (ofFinEmbEquiv.symm s)).det = _ from
    det_transpose (X.submatrix (ofFinEmbEquiv.symm s) id)]
  nlinarith only [sq_nonneg ((X.submatrix (ofFinEmbEquiv.symm s) id).det -
    (Y.submatrix (ofFinEmbEquiv.symm s) id).det)]

private lemma weighted {m l : ℕ} (X : Matrix (Fin m) (Fin l) ℝ) (u : Fin m → ℝ) (c : ℝ)
    (h : ∀ e : Fin l ↪o Fin m, c ≤ ∏ i, u (e i)) :
    c * (Xᵀ * X).det ≤ (Xᵀ * diagonal u * X).det := by
  rw [gram, det_mul_eq_sum_minors, Finset.mul_sum]
  apply sum_le_sum
  intro s _
  let e := ofFinEmbEquiv.symm s
  let B := X.submatrix e id
  have he : (Xᵀ * diagonal u).submatrix id e = Bᵀ * diagonal (fun i ↦ u (e i)) := by
    ext i j
    simp [B, submatrix_apply, mul_diagonal]
  change c * B.det ^ 2 ≤ ((Xᵀ * diagonal u).submatrix id e).det * B.det
  rw [he, det_mul, det_transpose, det_diagonal]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (h e)) (sq_nonneg B.det)]

private abbrev flat {n k : ℕ} (X : Frame n k) := X.submatrix (interlace n) (interlace k)

private lemma flat_gram {n k : ℕ} (X Y : Frame n k) :
    ((flat X)ᵀ * flat Y).det = (Xᵀ * Y).det := by
  rw [← det_submatrix_equiv_self (interlace k) (Xᵀ * Y),
    submatrix_mul _ _ _ _ _ (interlace n).bijective]
  rfl

private lemma flat_weight {n k : ℕ} (d : Fin n → ℝ) (X : Frame n k) :
    ((flat X)ᵀ * diagonal (fun i : Fin (n * 2) ↦ d i.divNat) * flat X).det =
      (Xᵀ * weight d * X).det := by
  rw [← det_submatrix_equiv_self (interlace k) (Xᵀ * weight d * X),
    submatrix_mul _ _ _ _ _ (interlace n).bijective,
    submatrix_mul _ _ _ _ _ (interlace n).bijective]
  have h : (weight d).submatrix (interlace n) (interlace n) = diagonal (fun i ↦ d i.divNat) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [weight, submatrix_apply, paired]
    · simp [weight, submatrix_apply, h]
  rw [h]
  rfl

private lemma frame_bound {n k : ℕ} (hk : k ≤ n) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hm : Monotone d) (X : Frame n k) (hx : Xᵀ * form n * X = form k) :
    (∏ i : Fin k, d (i.castLE hk) ^ 2) ≤ (Xᵀ * weight d * X).det := by
  let Y := form n * X
  have hxy : (Xᵀ * Y).det = 1 := by
    change (Xᵀ * (form n * X)).det = 1
    rw [← Matrix.mul_assoc, hx]
    exact SymplecticGroup.det_eq_one (SymplecticGroup.J_mem _ _)
  have hyy : Yᵀ * Y = Xᵀ * X := by
    change (form n * X)ᵀ * (form n * X) = _
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (form n)ᵀ, J_transpose, Matrix.neg_mul,
      J_squared, neg_neg, Matrix.one_mul]
  have h := mixed (flat X) (flat Y)
  rw [flat_gram, flat_gram, flat_gram, hxy, hyy] at h
  have vol : 1 ≤ (Xᵀ * X).det := by linarith only [h]
  have lo := weighted (flat X) (fun i : Fin (n * 2) ↦ d i.divNat) _ (minor_product hk d hd hm)
  rw [flat_weight, flat_gram] at lo
  exact (le_mul_of_one_le_right (prod_nonneg (fun i _ ↦ sq_nonneg _)) vol).trans lo

private abbrev pick {n k : ℕ} (hk : k ≤ n) : Idx k → Idx n :=
  Sum.map (Fin.castLE hk) (Fin.castLE hk)

private lemma compress {n k : ℕ} (hk : k ≤ n) (S A : Frame n n) :
    (S.submatrix id (pick hk))ᵀ * A * S.submatrix id (pick hk) =
      (Sᵀ * A * S).submatrix (pick hk) (pick hk) := by
  rw [submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_mul _ _ _ id _ Function.bijective_id]
  rfl

private lemma pick_form {n k : ℕ} (hk : k ≤ n) :
    (form n).submatrix (pick hk) (pick hk) = form k := by
  ext i j
  cases i <;> cases j <;> simp [pick, form, J, submatrix_apply, Matrix.one_apply, Fin.castLE_inj]

private lemma pick_weight {n k : ℕ} (hk : k ≤ n) (d : Fin n → ℝ) :
    ((weight d).submatrix (pick hk) (pick hk)).det = ∏ i : Fin k, d (i.castLE hk) ^ 2 := by
  have inj : Function.Injective (pick hk) :=
    Sum.map_injective.mpr ⟨Fin.castLE_injective _, Fin.castLE_injective _⟩
  rw [weight, submatrix_diagonal _ _ inj, det_diagonal, Fintype.prod_sum_type, ← prod_mul_distrib]
  simp [pick, pow_two]

end SymplecticDet

open SymplecticDet in
/-- **Symplectic determinant minimum from a supplied ordered Williamson diagonalization.**
Let $A$ be real positive definite of size $2n$, and suppose a symplectic matrix $S$ is given
with $S^{\mathsf T}AS=\operatorname{diag}(D,D)$, where the diagonal entries $d_j$ of $D$ are
nondecreasing. For $k\le n$, the least determinant of $M^{\mathsf T}AM$ among real $2n$-by-$2k$
matrices satisfying $M^{\mathsf T}J_{2n}M=J_{2k}$ is $\prod_{j=1}^k d_j^2$. The first $k$
columns in each half of $S$ together form a minimizing frame.

Source: R. Bhatia and T. Jain, *On symplectic eigenvalues of positive definite matrices*, Journal
of Mathematical Physics 56 (2015), 112201 (https://doi.org/10.1063/1.4935852), read in
arXiv:1803.04647v1, Theorem 5(ii), (22), p. 6 (https://arxiv.org/pdf/1803.04647v1#page=6),
states the determinant minimum for $1\le k\le n$. The equality case after (45), p. 16, gives the
minimizing symplectic eigenvector columns. Here their ordered diagonalization is a hypothesis;
the empty-frame case $k=0$ is derived here. -/
theorem PosDef.isLeast_det_of_symplectic_diagonalization {n k : ℕ} (hk : k ≤ n)
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef)
    (S : symplecticGroup (Fin n) ℝ) (d : Fin n → ℝ) (hm : Monotone d)
    (hD : S.valᵀ * A * S.val = diagonal (Sum.elim d d)) :
    let M₀ := S.val.submatrix id (Sum.map (Fin.castLE hk) (Fin.castLE hk))
    (M₀ᵀ * J (Fin n) ℝ * M₀ = J (Fin k) ℝ ∧
      (M₀ᵀ * A * M₀).det = ∏ i : Fin k, d (i.castLE hk) ^ 2) ∧
    IsLeast {r : ℝ | ∃ M : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ,
      Mᵀ * J (Fin n) ℝ * M = J (Fin k) ℝ ∧ (Mᵀ * A * M).det = r}
      (∏ i : Fin k, d (i.castLE hk) ^ 2) := by
  intro M₀
  have hS := SymplecticGroup.mem_iff'.mp S.2
  have hM : M₀ᵀ * form n * M₀ = form k := by rw [compress hk S.val (form n), hS, pick_form]
  have hval : (M₀ᵀ * A * M₀).det = ∏ i : Fin k, d (i.castLE hk) ^ 2 := by
    rw [compress hk S.val A, hD, pick_weight hk d]
  have hu : IsUnit S.val := S.val.isUnit_iff_isUnit_det.mpr (SymplecticGroup.symplectic_det S.2)
  have hd (i : Fin n) : 0 ≤ d i := by
    have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff hu).mpr hA
    change (S.valᵀ * A * S.val).PosDef at h
    rw [hD] at h
    exact ((posDef_diagonal_iff.mp h) (Sum.inl i)).le
  refine ⟨⟨hM, hval⟩, ⟨M₀, hM, hval⟩, ?_⟩
  rintro _ ⟨M, hj, rfl⟩
  let X := (S⁻¹).val * M
  have rep : S.val * X = M := by
    rw [show S.val * X = (S.val * (S⁻¹).val) * M from (Matrix.mul_assoc ..).symm]
    have h := congrArg Subtype.val (mul_inv_cancel S)
    change S.val * (S⁻¹).val = 1 at h
    rw [h, Matrix.one_mul]
  have ident (B : Frame n n) : Mᵀ * B * M = Xᵀ * (S.valᵀ * B * S.val) * X := by
    conv_lhs => rw [← rep, transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [ident, hS] at hj
  rw [ident, hD]
  exact frame_bound hk d hd hm X hj

end Matrix
