/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import MathlibExt.LinearAlgebra.Matrix.Compound
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Gram pseudodeterminants from maximal-rank minors

For a real symmetric matrix the product of the nonzero eigenvalues is, up to the sign
$(-1)^{\operatorname{rank}}$, the characteristic-polynomial coefficient at the nullity. The
coefficient formula for principal minors turns this value into a compound trace. For a real
Gram matrix, Cauchy–Binet then gives a sum of squares.
-/

open Matrix Finset Polynomial

namespace Matrix

/-- **Pseudodeterminant of a Hermitian matrix, with the empty product equal to one.**

For a real or complex Hermitian matrix $H$, multiply all its nonzero real eigenvalues,
counting their algebraic multiplicities. With no nonzero eigenvalues the product is one.

Source: O. Knill, *Cauchy–Binet for pseudo-determinants*, Linear Algebra and its Applications
459 (2014), 522–547, [DOI](https://doi.org/10.1016/j.laa.2014.07.013), read in
[arXiv:1306.0062v1, p. 2](https://arxiv.org/pdf/1306.0062v1#page=2), defines the product for
nonzero matrices. That version separately assigns zero to the zero matrix; here the empty
product is used instead. -/
@[expose] public noncomputable def IsHermitian.pseudoDeterminant {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) : ℝ :=
  ∏ i with hA.eigenvalues i ≠ 0, hA.eigenvalues i

namespace GramPseudodeterminant

/- The characteristic coefficient at the nullity is the signed product of the nonzero
eigenvalues, including the empty product when the rank is zero. -/
private theorem charpoly_coeff_rank {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian) :
    H.charpoly.coeff (n - H.rank) = (-1 : ℝ) ^ H.rank * hH.pseudoDeterminant := by
  classical
  let e := hH.eigenvalues
  have hr : H.rank = (univ.filter fun i => e i ≠ 0).card := by
    rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hz : (univ.filter fun i => e i = 0).card = n - H.rank := by
    have h := card_filter_add_card_filter_not (s := univ) (fun i => e i = 0)
    rw [← hr, card_univ, Fintype.card_fin] at h
    exact Nat.eq_sub_of_add_eq h
  have hX : (∏ i with e i = 0, (X - C (e i))) = X ^ (n - H.rank) := by
    calc
      _ = ∏ i ∈ univ.filter (fun i => e i = 0), X := by
        apply prod_congr rfl
        intro i hi
        simp [(mem_filter.mp hi).2]
      _ = _ := by rw [prod_const, hz]
  rw [hH.charpoly_eq]
  change (∏ i, (X - C (e i))).coeff (n - H.rank) = _
  rw [← prod_filter_mul_prod_filter_not univ (fun i => e i = 0) (fun i => X - C (e i)), hX,
    coeff_X_pow_mul']
  simp only [le_refl, ite_true, Nat.sub_self, coeff_zero_eq_eval_zero, eval_prod, eval_sub,
    eval_X, eval_C, zero_sub]
  rw [prod_neg, ← hr]
  rfl

/- The coefficient of degree `n - k` in the characteristic polynomial is the signed
trace of the `k`th compound matrix. -/
private theorem coeff_eq_compound_trace {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k ≤ n) :
    M.charpoly.coeff (n - k) = (-1 : R) ^ k * (Matrix.compound k M).trace := by
  classical
  have h := Matrix.charpoly_coeff_eq_sum_minors M k (by simpa using hk)
  rw [Fintype.card_fin] at h
  rw [h]
  congr 1
  rw [Finset.sum_subtype (p := (· ∈ Set.powersetCard (Fin n) k)) _ (by simp)]
  apply Finset.sum_congr rfl
  intro s _
  exact (Matrix.det_submatrix_equiv_self (s.val.orderIsoOfFin s.prop).toEquiv
    (M.submatrix Subtype.val Subtype.val)).symm

/- Transposing a matrix transposes its compound, since it transposes each ordered minor. -/
private theorem compound_transpose {R ι κ : Type*} [CommRing R] [LinearOrder ι] [LinearOrder κ]
    (k : ℕ) (A : Matrix ι κ R) : compound k Aᵀ = (compound k A)ᵀ := by
  ext I J
  exact det_transpose (A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm J)
    (Set.powersetCard.ofFinEmbEquiv.symm I))

variable {m n : ℕ}

/- The trace of the `k`th compound of the column Gram matrix sums the squared `k`-minors. -/
private theorem trace_compound_transpose_mul (k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (compound k (Aᵀ * A)).trace = ∑ I : Set.powersetCard (Fin m) k,
      ∑ J : Set.powersetCard (Fin n) k, (compound k A I J) ^ 2 := by
  rw [Matrix.compound_mul, compound_transpose]
  change (∑ J, ∑ I, compound k A I J * compound k A I J) = _
  simp only [pow_two]
  exact Finset.sum_comm

/- The trace of the `k`th compound of the row Gram matrix sums the same squared minors. -/
private theorem trace_compound_mul_transpose (k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (compound k (A * Aᵀ)).trace = ∑ I : Set.powersetCard (Fin m) k,
      ∑ J : Set.powersetCard (Fin n) k, (compound k A I J) ^ 2 := by
  rw [Matrix.compound_mul, compound_transpose]
  change (∑ I, ∑ J, compound k A I J * compound k A I J) = _
  simp only [pow_two]

/- There is exactly one pair of empty subsets, and the corresponding minor is one. -/
private theorem zero_minors (A : Matrix (Fin m) (Fin n) ℝ) :
    (∑ I : Set.powersetCard (Fin m) 0,
      ∑ J : Set.powersetCard (Fin n) 0, (compound 0 A I J) ^ 2) = 1 := by
  have hcard (d : ℕ) : Fintype.card (Set.powersetCard (Fin d) 0) = 1 := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.choose_zero_right]
  simp [hcard]

private lemma columnHermitian {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).IsHermitian := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_self A

private lemma rowHermitian {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A * Aᵀ).IsHermitian := by
  simpa only [Matrix.transpose_transpose] using columnHermitian Aᵀ

private lemma remove_sign (k : ℕ) {x y : ℝ} (h : (-1 : ℝ) ^ k * x = (-1 : ℝ) ^ k * y) :
    x = y := mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) h

private lemma pdet_eq_trace_compound {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (h : H.IsHermitian) :
    h.pseudoDeterminant = (compound H.rank H).trace := by
  have hk : H.rank ≤ n := by simpa using H.rank_le_card_width
  exact remove_sign _ ((charpoly_coeff_rank H h).symm.trans (coeff_eq_compound_trace H H.rank hk))

/-- **The two Gram pseudodeterminants equal the sum of squares of all maximal-rank minors.**

Let $A$ be a real $m\times n$ matrix of rank $k$. For row and column sets $I,J$ of size $k$,
write $A[I,J]$ for the square submatrix in increasing index order. The product of the nonzero
eigenvalues of $A^TA$ equals that of $AA^T$, and both equal
$\sum_{|I|=|J|=k}\det(A[I,J])^2$. Repeated nonzero eigenvalues are counted with multiplicity.
At $k=0$ there is a single empty minor, with determinant one.

Source: O. Knill, *Cauchy–Binet for pseudo-determinants*, Linear Algebra and its Applications
459 (2014), 522–547, [DOI](https://doi.org/10.1016/j.laa.2014.07.013), read in
[arXiv:1306.0062v1, Corollary 4, p. 10](https://arxiv.org/pdf/1306.0062v1#page=10),
for the positive-rank identity. The source sets the pseudodeterminant of the zero matrix
to zero on p. 2. The rank-zero value one under the empty-product convention is proved here. -/
public theorem gram_pseudodeterminant_eq_sum_sq_minors {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk : A.rank = k) :
    let hCol : (Aᵀ * A).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        isHermitian_conjTranspose_mul_self A
    let hRow : (A * Aᵀ).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        isHermitian_mul_conjTranspose_self A
    hCol.pseudoDeterminant = hRow.pseudoDeterminant ∧
      hCol.pseudoDeterminant = (∑ I : Set.powersetCard (Fin m) k,
        ∑ J : Set.powersetCard (Fin n) k, (compound k A I J) ^ 2) ∧
      (k = 0 → hCol.pseudoDeterminant = 1) := by
  have hc := pdet_eq_trace_compound (columnHermitian A)
  have hr := pdet_eq_trace_compound (rowHermitian A)
  rw [rank_transpose_mul_self, hk, trace_compound_transpose_mul] at hc
  rw [rank_self_mul_transpose, hk, trace_compound_mul_transpose] at hr
  refine ⟨hc.trans hr.symm, hc, ?_⟩
  rintro rfl
  exact hc.trans (zero_minors A)

end GramPseudodeterminant

end Matrix
