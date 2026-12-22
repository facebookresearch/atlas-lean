/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.GaussianGraphicalModel
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Precision and its determinant from the families of an ordered DAG

Each parent set contains only earlier vertices. Regressing each vertex on its parents gives
a unit triangular change of variables whose residuals have diagonal covariance. A family
precision matrix minus its parent precision matrix, both zero-extended, is the rank-one
contribution from that residual. No completion-existence assumption about partial input data
is needed: the input here is the completed, positive definite covariance itself.
-/

open Matrix Finset
open MathlibExt.Probability.Statistics.GaussianGraphicalModel

namespace Matrix.DAGPrecision

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- **Principal covariance block on a vertex set.**

Given a real square matrix $S$ and a subset $A$ of its indices, $S_A$ retains exactly the
rows and columns indexed by $A$. In particular $S_\varnothing$ is a zero-dimensional matrix.

Source: E. Ben-David and B. Rajaratnam, *Positive definite completion problems for directed
acyclic graphs*, [arXiv:1201.0310v2, p. 6](https://arxiv.org/pdf/1201.0310v2#page=6),
notation preceding (2.5). -/
@[expose] public noncomputable def principal {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (A : Finset (Fin n)) : Matrix A A ℝ := S.submatrix Subtype.val Subtype.val

/-- **Extend a principal block by zeros.**

A real matrix on an index subset $A$ is embedded in the ambient square matrix by preserving
its entries on $A\times A$ and setting every other entry to zero. The empty block extends
to the zero matrix.

Source: E. Ben-David and B. Rajaratnam, *Positive definite completion problems for directed
acyclic graphs*, [arXiv:1201.0310v2](https://arxiv.org/pdf/1201.0310v2#page=23),
Definition 5.1(ii), p. 23, for zero filling, specialized here to a principal block. -/
@[expose] public noncomputable def extend {n : ℕ} (A : Finset (Fin n)) (B : Matrix A A ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ if hj : j ∈ A then if hk : k ∈ A then B ⟨j, hj⟩ ⟨k, hk⟩ else 0 else 0

private noncomputable def beta {n : ℕ} (S : Mat n) (i : Fin n) (A : Finset (Fin n)) : A → ℝ :=
  (principal S A)⁻¹ *ᵥ (fun j : A ↦ S j i)
private noncomputable def residual {n : ℕ} (S : Mat n) (i : Fin n) (A : Finset (Fin n))
    (j : Fin n) : ℝ :=
  (if j = i then 1 else 0) - (if hj : j ∈ A then beta S i A ⟨j,hj⟩ else 0)
private noncomputable def variance {n : ℕ} (S : Mat n) (i : Fin n) (A : Finset (Fin n)) : ℝ :=
  S i i - ∑ j : A, S i j * beta S i A j

private def Ordered {n : ℕ} (pa : Fin n → Finset (Fin n)) : Prop := ∀ i, ∀ j ∈ pa i, j < i

private def Markov {n : ℕ} (S : Mat n) (pa : Fin n → Finset (Fin n)) : Prop :=
  ∀ i j, j < i → j ∉ pa i → S j i = ∑ k : pa i, S j k * beta S i (pa i) k

private noncomputable def columns {n : ℕ} (S : Mat n) (pa : Fin n → Finset (Fin n)) : Mat n :=
  Matrix.of fun j i ↦ residual S i (pa i) j

private def famIndex {n : ℕ} (i : Fin n) (A : Finset (Fin n)) : Unit ⊕ A → Fin n :=
  Sum.elim (fun _ ↦ i) Subtype.val
private noncomputable def famBlock {n : ℕ} (S : Mat n) (i : Fin n) (A : Finset (Fin n)) :=
  S.submatrix (famIndex i A) (famIndex i A)
private noncomputable def locVec {n : ℕ} (S : Mat n) (i : Fin n) (A : Finset (Fin n)) :
    Unit ⊕ A → ℝ :=
  Sum.elim (fun _ ↦ 1) (fun j ↦ - beta S i A j)

section

variable {n : ℕ} {S : Mat n} {i : Fin n} {A : Finset (Fin n)}

private theorem famIndex_injective (hi : i ∉ A) : Function.Injective (famIndex i A) := by
  apply Sum.elim_injective.mpr
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, Subtype.val_injective,
    fun _ j he ↦ hi (he ▸ j.property)⟩

private theorem famBlock_posDef (hS : S.PosDef) (hi : i ∉ A) : (famBlock S i A).PosDef :=
  hS.submatrix (famIndex_injective hi)

private theorem principal_posDef (hS : S.PosDef) (A : Finset (Fin n)) : (principal S A).PosDef :=
  hS.submatrix Subtype.val_injective

private theorem schur_apply_eq_variance (S : Mat n) (i : Fin n) (A : Finset (Fin n)) :
    let F := famBlock S i A
    (F.toBlocks₁₁ - F.toBlocks₁₂ * F.toBlocks₂₂⁻¹ * F.toBlocks₂₁) () () = variance S i A := by
  dsimp only
  rw [Matrix.mul_assoc]
  rfl

/- Conditional variance is the unique entry of the inverse of the leading precision block. -/
private theorem inv_precisionBlock_apply (hS : S.PosDef) (hi : i ∉ A) :
    (((famBlock S i A)⁻¹.toBlocks₁₁)⁻¹) () () = variance S i A := by
  rw [MathlibExt.Probability.Statistics.GaussianGraphicalModel.inv_toBlocks₁₁_inv
    (famBlock_posDef hS hi)]
  exact schur_apply_eq_variance S i A

private theorem variance_pos (hS : S.PosDef) (hi : i ∉ A) : 0 < variance S i A := by
  rw [← inv_precisionBlock_apply hS hi]
  have hK : ((famBlock S i A)⁻¹.toBlocks₁₁).PosDef :=
    (famBlock_posDef hS hi).inv.submatrix Sum.inl_injective
  exact hK.inv.diag_pos

/- The family determinant is the parent determinant times the residual variance. -/
private theorem det_famBlock (hS : S.PosDef) (i : Fin n) (A : Finset (Fin n)) :
    (famBlock S i A).det = (principal S A).det * variance S i A := by
  let F := famBlock S i A
  have hD : F.toBlocks₂₂.PosDef := principal_posDef hS A
  let := hD.isUnit.invertible
  have h := det_fromBlocks₂₂ F.toBlocks₁₁ F.toBlocks₁₂ F.toBlocks₂₁ F.toBlocks₂₂
  rw [fromBlocks_toBlocks, invOf_eq_nonsing_inv, det_unique (F.toBlocks₁₁ - _),
    schur_apply_eq_variance S i A] at h
  exact h

end

section

/- Adding the child to its parent block changes the embedded precision matrix by the
outer product of the local residual coefficients, scaled by inverse residual variance. -/
private theorem family_update {n : ℕ} (S : Mat n) (hS : S.PosDef) (i : Fin n) (A : Finset (Fin n))
    (hi : i ∉ A) :
    (famBlock S i A)⁻¹ - Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 (principal S A)⁻¹ =
      (variance S i A)⁻¹ • Matrix.vecMulVec (locVec S i A) (locVec S i A) := by
  classical
  let M := famBlock S i A
  let D := principal S A
  have hD : D.PosDef := principal_posDef hS A
  have hDD : D * D⁻¹ = 1 := D.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hD.det_pos.ne')
  have hnormal : D *ᵥ beta S i A = fun j : A ↦ S j i := by
    change D *ᵥ (D⁻¹ *ᵥ _) = _
    rw [mulVec_mulVec, hDD, one_mulVec]
  have hrow : M.toBlocks₁₂ * D⁻¹ = Matrix.of (fun (_ : Unit) (j : A) ↦ beta S i A j) := by
    ext u j
    change (∑ k : A, S i k * D⁻¹ k j) = ∑ k : A, D⁻¹ j k * S k i
    apply Finset.sum_congr rfl
    intro k _
    have hs : S i k = S k i := hS.isHermitian.apply k i
    have hd : D⁻¹ k j = D⁻¹ j k := hD.inv.isHermitian.apply j k
    rw [hs, hd, mul_comm]
  have hv : variance S i A ≠ 0 := (variance_pos hS hi).ne'
  -- The family covariance maps the residual vector to the child axis.
  have hres : M *ᵥ locVec S i A = Sum.elim (fun _ ↦ variance S i A) (fun _ ↦ 0) := by
    funext x
    rcases x with u | j
    · simp [M, famBlock, famIndex, locVec, variance, mulVec, dotProduct, Fintype.sum_sum_type,
        sub_eq_add_neg]
    · have hj := congrFun hnormal j
      change (∑ k : A, S j k * beta S i A k) = S j i at hj
      have hz : S j i + -(∑ k : A, S j k * beta S i A k) = 0 := by rw [hj, add_neg_cancel]
      simpa [M, famBlock, famIndex, locVec, mulVec, dotProduct, Fintype.sum_sum_type] using hz
  have hpad : M * fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 D⁻¹ =
      fromBlocks 0 (Matrix.of fun (_ : Unit) (j : A) ↦ beta S i A j) 0 1 := by
    nth_rewrite 1 [← fromBlocks_toBlocks M]
    rw [fromBlocks_multiply]
    simp [show M.toBlocks₂₂ = D from rfl, hDD, hrow]
  apply sub_eq_iff_eq_add.mpr
  apply Matrix.inv_eq_right_inv
  change M * (_ + fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 D⁻¹) = 1
  rw [Matrix.mul_add, Matrix.mul_smul, mul_vecMulVec, hres, hpad]
  ext (u | j) (v | k) <;>
    simp [Matrix.vecMulVec_apply, locVec, Matrix.one_apply, hv]

end

section

open Finset Matrix

variable {n : ℕ} {i : Fin n} {A : Finset (Fin n)}

/- The child is the left summand; the right summand keeps each parent at its original index. -/
private def famEquiv (hi : i ∉ A) : (Unit ⊕ ↥A) ≃ ↥(insert i A) where
  toFun x := ⟨famIndex i A x, by cases x with
    | inl _ => exact mem_insert_self _ _
    | inr a => exact mem_insert_of_mem a.property⟩
  invFun j := if h : j.val = i then Sum.inl ()
    else Sum.inr ⟨j.val, (mem_insert.mp j.property).resolve_left h⟩
  left_inv := by
    rintro (⟨⟩ | a)
    · simp [famIndex]
    · have ha : a.val ≠ i := fun h ↦ hi (h ▸ a.property)
      simp [famIndex, ha]
  right_inv := by
    intro j
    apply Subtype.ext
    by_cases hj : j.val = i <;> simp [famIndex, hj]

@[simp] private theorem famEquiv_val (hi : i ∉ A) (x : Unit ⊕ ↥A) :
    (famEquiv hi x).val = famIndex i A x := rfl

variable (S : Mat n)

/- Simultaneously reindexing the rows and columns does not change the family determinant. -/
private theorem det_famBlock_reindex (hi : i ∉ A) :
    (famBlock S i A).det = (principal S (insert i A)).det :=
  Matrix.det_submatrix_equiv_self (famEquiv hi) (principal S (insert i A))

private theorem extend_parent_apply (hi : i ∉ A) (B : Matrix A A ℝ) (a b : Unit ⊕ ↥A) :
    extend A B (famIndex i A a) (famIndex i A b) =
      Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 B a b := by
  cases a <;> cases b <;> simp [extend, famIndex, hi]

private theorem residual_famIndex (hi : i ∉ A) (a : Unit ⊕ ↥A) :
    residual S i A (famIndex i A a) = locVec S i A a := by
  cases a with
  | inl u => simp [residual, locVec, famIndex, hi]
  | inr a =>
    have ha : a.val ≠ i := fun h ↦ hi (h ▸ a.property)
    simp [residual, locVec, famIndex, ha]

/- Zero extension carries the child-first update to the ambient matrix. -/
private theorem embed_family_update (hi : i ∉ A)
    (h : (famBlock S i A)⁻¹ - Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 (principal S A)⁻¹ =
      (variance S i A)⁻¹ • Matrix.vecMulVec (locVec S i A) (locVec S i A)) :
    extend (insert i A) (principal S (insert i A))⁻¹ - extend A (principal S A)⁻¹ =
      (variance S i A)⁻¹ • Matrix.vecMulVec (residual S i A) (residual S i A) := by
  let e := famEquiv hi
  have inside (a b : Unit ⊕ ↥A) :
      extend (insert i A) (principal S (insert i A))⁻¹ (famIndex i A a) (famIndex i A b) =
        (famBlock S i A)⁻¹ a b := by
    have ha : famIndex i A a ∈ insert i A := (e a).property
    have hb : famIndex i A b ∈ insert i A := (e b).property
    simp only [extend, Matrix.of_apply, dite_eq_left ha, dite_eq_left hb]
    exact congrArg (fun M : Matrix (Unit ⊕ ↥A) (Unit ⊕ ↥A) ℝ ↦ M a b)
        (Matrix.inv_submatrix_equiv (principal S (insert i A)) e e).symm
  ext j k
  by_cases hj : j ∈ insert i A
  · by_cases hk : k ∈ insert i A
    · obtain ⟨a, ha⟩ := e.surjective ⟨j, hj⟩
      obtain ⟨b, hb⟩ := e.surjective ⟨k, hk⟩
      have hja : famIndex i A a = j := congrArg Subtype.val ha
      have hkb : famIndex i A b = k := congrArg Subtype.val hb
      rw [← hja, ← hkb]
      simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, inside,
        extend_parent_apply hi, residual_famIndex S hi] using
        congrArg (fun M : Matrix (Unit ⊕ ↥A) (Unit ⊕ ↥A) ℝ ↦ M a b) h
    · rw [mem_insert, not_or] at hk
      simp [extend, residual, Matrix.vecMulVec_apply, hk.1, hk.2]
  · rw [mem_insert, not_or] at hj
    simp [extend, residual, Matrix.vecMulVec_apply, hj.1, hj.2]

end

section

open Matrix

variable {n : ℕ} (S : Mat n) (pa : Fin n → Finset (Fin n))

/- The covariance with residual `i` subtracts the fitted parent contribution. -/
private theorem cov_residual_apply (j i : Fin n) :
    (S * columns S pa) j i = S j i - ∑ k : pa i, S j k * beta S i (pa i) k := by
  simp only [Matrix.mul_apply, columns, of_apply, residual, mul_sub, Finset.sum_sub_distrib]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  calc
    _ = ∑ k, if h : k ∈ pa i then S j k * beta S i (pa i) ⟨k, h⟩ else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k ∈ pa i <;> simp [hk]
    _ = _ := (Finset.sum_attach_eq_sum_dite (pa i) (fun k ↦ S j k * beta S i (pa i) k)).symm

/- Under the Markov condition the residual is uncorrelated with every earlier variable. -/
private theorem cov_residual_zero {S : Mat n} {pa : Fin n → Finset (Fin n)}
    (hS : S.PosDef) (hM : Markov S pa) {i j : Fin n} (hj : j < i) :
    (S * columns S pa) j i = 0 := by
  rw [cov_residual_apply, sub_eq_zero]
  by_cases hji : j ∈ pa i
  · have hD : (principal S (pa i)).PosDef := hS.submatrix Subtype.val_injective
    have hnormal : principal S (pa i) *ᵥ beta S i (pa i) = fun k : pa i ↦ S k i := by
      rw [beta, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD.det_pos.ne'),
        one_mulVec]
    exact (congrFun hnormal ⟨j, hji⟩).symm
  · exact hM i j hj hji

/- The covariance of variable `i` with its own residual is its residual variance. -/
private theorem cov_residual_diag (i : Fin n) : (S * columns S pa) i i = variance S i (pa i) :=
  cov_residual_apply S pa i i

/- With ordered parents, all residual columns vanish below the diagonal. -/
private theorem columns_upper (hp : Ordered pa) (i j : Fin n) (hji : j < i) :
    columns S pa i j = 0 := by
  have hi : i ∉ pa j := fun h ↦ (not_lt_of_gt hji) (hp j i h)
  simp [columns, residual, hji.ne', hi]

/- With ordered parents, each residual has coefficient one at its own index. -/
private theorem columns_diag (hp : Ordered pa) (i : Fin n) : columns S pa i i = 1 := by
  have hi : i ∉ pa i := fun h ↦ (lt_irrefl i) (hp i i h)
  simp [columns, residual, hi]

end

section

variable {n : ℕ} {S T : Mat n} {d : Fin n → ℝ}

/- If `S` is symmetric and `S * T` is lower triangular with diagonal `d`, then the
unit upper triangular change of basis `T` takes `S` to `diagonal d` by congruence. -/
private theorem transpose_mul_mul_eq_diagonal_of_triangular (hS : S.IsSymm)
    (hupper : ∀ i j, j < i → T i j = 0) (hunit : ∀ i, T i i = 1)
    (hlower : ∀ j i, j < i → (S * T) j i = 0) (hdiag : ∀ i, (S * T) i i = d i) :
    Tᵀ * S * T = diagonal d := by
  rw [Matrix.mul_assoc]
  have ht : Tᵀ.IsLowerTriangular := fun i j hij ↦ hupper j i hij
  have hst : (S * T).IsLowerTriangular := fun i j hij ↦ hlower i j hij
  have hl : (Tᵀ * (S * T)).IsLowerTriangular := ht.mul hst
  have hs : (Tᵀ * (S * T)).IsSymm := by
    simp only [IsSymm, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [diagonal_apply_ne d hij.ne]
    exact hl hij
  · rw [diagonal_apply_eq, Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [transpose_apply, hunit, one_mul, hdiag]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hki | hik
      · rw [hlower k i hki, mul_zero]
      · rw [transpose_apply, hupper k i hik, zero_mul]
    · simp
  · rw [diagonal_apply_ne' d hji.ne, ← hs.apply i j]
    exact hl hji

/- The inverse and its determinant from a unit upper triangular factor and positive pivots. -/
private theorem inv_and_det_of_unit_upper_triangular (hS : S.PosDef)
    (hupper : ∀ i j, j < i → T i j = 0) (hunit : ∀ i, T i i = 1)
    (hlower : ∀ j i, j < i → (S * T) j i = 0) (hdiag : ∀ i, (S * T) i i = d i)
    (hpos : ∀ i, 0 < d i) :
    S⁻¹ = T * diagonal (fun i ↦ (d i)⁻¹) * Tᵀ ∧ (S⁻¹).det = ∏ i, (d i)⁻¹ := by
  have hc := transpose_mul_mul_eq_diagonal_of_triangular hS.isHermitian.isSymm
    hupper hunit hlower hdiag
  rw [Matrix.mul_assoc] at hc
  have ht : T.IsUpperTriangular := fun i j hij ↦ hupper i j hij
  have hdet : T.det = 1 := by simp [det_of_isUpperTriangular ht, hunit]
  have hT : IsUnit T := T.isUnit_iff_isUnit_det.mpr (hdet ▸ isUnit_one)
  have hinv : S⁻¹ = T * diagonal (fun i ↦ (d i)⁻¹) * Tᵀ := by
    apply Matrix.inv_eq_left_inv
    apply hT.mul_right_cancel
    simp only [Matrix.mul_assoc, hc, diagonal_mul_diagonal, inv_mul_cancel₀ (hpos _).ne',
      diagonal_one, Matrix.mul_one, Matrix.one_mul]
  exact ⟨hinv, by simp only [hinv, det_mul, det_transpose, hdet, det_diagonal, one_mul, mul_one]⟩

end

section

/- Expanding a weighted product of a matrix and its transpose as outer products of its columns. -/
private theorem columns_expand {n : ℕ} (S : Mat n) (pa : Fin n → Finset (Fin n)) :
    columns S pa * diagonal (fun i ↦ (variance S i (pa i))⁻¹) * (columns S pa)ᵀ =
      ∑ i, (variance S i (pa i))⁻¹ • vecMulVec (residual S i (pa i)) (residual S i (pa i)) := by
  ext j k
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_diagonal, transpose_apply,
    columns, of_apply, vecMulVec_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/- Once the variance is the Schur-complement factor of the family determinant,
its reciprocal is the determinant ratio of the parent and family blocks. -/
private theorem det_ratio {d a b : ℝ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a = b * d) :
    d⁻¹ = b / a := by rw [h]; field_simp

end

/-- **Precision matrix and determinant of a covariance on an ordered DAG.**

Let $S$ be a real positive definite covariance matrix on ordered vertices. For each vertex
$i$, choose a parent set $P_i$ consisting of earlier vertices and let $F_i=P_i\cup\{i\}$.
For each earlier nonparent $j$, assume the covariance equation
$S_{ji}=S_{j,P_i}S_{P_i}^{-1}S_{P_i,i}$. Then $S^{-1}$ is the sum over $i$ of the
zero-extended family precision $S_{F_i}^{-1}$ minus the zero-extended parent precision
$S_{P_i}^{-1}$. Its determinant is the product of $\det S_{P_i}/\det S_{F_i}$. An empty
parent set contributes a zero-dimensional inverse block with determinant one, and its
covariance equation reduces to $S_{ji}=0$.

Source: E. Ben-David and B. Rajaratnam, *Positive definite completion problems for directed
acyclic graphs*, [arXiv:1201.0310v2](https://arxiv.org/pdf/1201.0310v2), equation (2.5),
p. 6, and Proposition 5.1(i)–(ii), pp. 23–24. The proposition gives both identities for
the completed covariance. The vertex numbering is reversed here so parents have smaller
indices. The empty-vertex case is proved here. -/
public theorem precision_decomposition {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (pa : Fin n → Finset (Fin n)) (hp : ∀ i, ∀ j ∈ pa i, j < i)
    (hM : ∀ i j, j < i → j ∉ pa i → S j i = ∑ k : pa i, S j k *
      ((principal S (pa i))⁻¹ *ᵥ (fun a : pa i ↦ S a i)) k) :
    S⁻¹ = (∑ i, (extend (insert i (pa i)) (principal S (insert i (pa i)))⁻¹ -
      extend (pa i) (principal S (pa i))⁻¹)) ∧
      S⁻¹.det = ∏ i, (principal S (pa i)).det / (principal S (insert i (pa i))).det := by
  have hi (i : Fin n) : i ∉ pa i := fun hm ↦ (lt_irrefl i) (hp i i hm)
  have hz (i : Fin n) := variance_pos hS (hi i)
  have htt := inv_and_det_of_unit_upper_triangular hS (columns_upper S pa hp) (columns_diag S pa hp)
    (fun j i hji ↦ cov_residual_zero hS hM hji) (cov_residual_diag S pa) hz
  constructor
  · rw [htt.1, columns_expand]
    exact Finset.sum_congr rfl fun i _ ↦ (embed_family_update S (hi i)
      (family_update S hS i (pa i) (hi i))).symm
  · rw [htt.2]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    apply det_ratio (principal_posDef hS (pa i)).det_pos.ne' (hz i).ne'
    rw [← det_famBlock_reindex S (hi i), det_famBlock hS i (pa i)]

end Matrix.DAGPrecision
