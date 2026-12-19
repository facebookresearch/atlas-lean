/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.Tactic.Ring

/-!
# Inverse interlacing for a positive rank-one update

At an old eigenvalue $a_i$, the characteristic polynomial of $D+vv^{\mathsf T}$ evaluates to
$-v_i^2\prod_{j\ne i}(a_i-a_j)$. This fixes every squared coordinate, including zeros when
a target eigenvalue coincides with an old one. Weak interlacing gives the correct signs;
choosing the nonnegative square roots fixes the vector itself.
-/

open Polynomial Finset

namespace Matrix

/- At `a i`, only the `i`th diagonal cofactor can contribute to the rank-one update.
This holds even if another diagonal entry equals `a i`. -/
private theorem eval_update {n : ℕ} (a v : Fin n → ℝ) (i : Fin n) :
    (Matrix.diagonal a + Matrix.vecMulVec v v).charpoly.eval (a i) =
      -(v i) ^ 2 * ∏ j ∈ Finset.univ.erase i, (a i - a j) := by
  rw [Matrix.eval_charpoly, Matrix.scalar_apply, sub_add_eq_sub_sub, Matrix.diagonal_sub,
    sub_eq_add_neg, ← Matrix.neg_vecMulVec, Matrix.det_add_vecMulVec, Matrix.det_diagonal,
    Matrix.adjugate_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (a i)), zero_add]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.neg_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · ring
  · intro k _ hki
    have hi : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩
    rw [Finset.prod_eq_zero hi (sub_self (a i)), zero_mul, mul_zero]

/- Agreement at `n` strictly increasing nodes identifies the characteristic polynomial
of an `n × n` matrix with the monic polynomial having the prescribed roots `b`. -/
private theorem charpoly_eq_prod_X_sub_C_of_eval {n : ℕ} (a b : Fin n → ℝ) (ha : StrictMono a)
    (M : Matrix (Fin n) (Fin n) ℝ) (h : ∀ i, M.charpoly.eval (a i) = ∏ j, (a i - b j)) :
    M.charpoly = ∏ j, (X - C (b j)) := by
  change M.charpoly = Lagrange.nodal Finset.univ b
  apply eq_of_degree_le_of_eval_index_eq Finset.univ ha.injective.injOn
  · simp
  · simp [Lagrange.degree_nodal]
  · exact M.charpoly_monic.leadingCoeff.trans Lagrange.nodal_monic.leadingCoeff.symm
  · intro i _
    simpa only [Lagrange.eval_nodal] using h i

variable {n : ℕ}

/- The residue weight at `a i`, with the diagonal factor taken outside the product. -/
private noncomputable def weight (a b : Fin n → ℝ) (i : Fin n) : ℝ :=
  (b i - a i) * ∏ j ∈ Finset.univ.erase i, ((a i - b j) / (a i - a j))

/- Strict monotonicity makes the omitted-factor denominator nonzero. -/
private theorem den_ne {a : Fin n → ℝ} (ha : StrictMono a) (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i, (a i - a j)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (ha.injective.ne (Finset.ne_of_mem_erase hj).symm)

/- Weak interlacing suffices for nonnegativity, including coincident endpoints. -/
private theorem weight_nonneg {a b : Fin n → ℝ} (ha : StrictMono a) (hlo : ∀ i, a i ≤ b i)
    (hhi : ∀ i j, i < j → b i ≤ a j) (i : Fin n) : 0 ≤ weight a b i := by
  apply mul_nonneg (sub_nonneg.mpr (hlo i))
  apply Finset.prod_nonneg
  intro j hj
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hji | hij
  · exact div_nonneg (sub_nonneg.mpr (hhi j i hji)) (sub_nonneg.mpr (ha hji).le)
  · rw [← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_nonneg (sub_nonneg.mpr ((ha hij).le.trans (hlo j))) (sub_nonneg.mpr (ha hij).le)

/- Clearing the denominator only needs distinct `a` nodes; the `b` nodes are unrestricted. -/
private theorem weight_scale {a : Fin n → ℝ} (b : Fin n → ℝ) (ha : StrictMono a) (i : Fin n) :
    -(weight a b i) * (∏ j ∈ Finset.univ.erase i, (a i - a j)) = ∏ j, (a i - b j) := by
  rw [weight, Finset.prod_div_distrib, ← neg_mul, neg_sub, mul_assoc,
    div_mul_cancel₀ _ (den_ne ha i)]
  exact Finset.mul_prod_erase Finset.univ (fun j ↦ a i - b j) (Finset.mem_univ i)

private lemma gap_of_adjacent {n : ℕ} (a b : Fin n → ℝ) (ha : StrictMono a)
    (hhi : ∀ i j : Fin n, j.val = i.val + 1 → b i ≤ a j) :
    ∀ i j, i < j → b i ≤ a j := by
  intro i j hij
  let k : Fin n := ⟨i.val + 1, by have h := j.isLt; exact lt_of_le_of_lt hij h⟩
  exact (hhi i k rfl).trans (ha.monotone (show k ≤ j from hij))

/-- **Squared coordinates of an update with prescribed spectrum.**

Let $D=\operatorname{diag}(a_1,\ldots,a_n)$ have strictly increasing real diagonal entries. If
$D+vv^{\mathsf T}$ has characteristic polynomial $\prod_j (X-b_j)$, then
$v_i^2=(b_i-a_i)\prod_{j\ne i}\frac{a_i-b_j}{a_i-a_j}$.
Only gaps between distinct original diagonal entries occur in denominators.

This coordinate formula is derived here by evaluating the updated determinant at $a_i$.
For the inverse problem it solves, see
R. S. Leite and C. Tomei, *The geometry of spectral interlacing*, Journal of Mathematical
Analysis and Applications 517 (2023), no. 1, Article 126605
([DOI](https://doi.org/10.1016/j.jmaa.2022.126605)), read in
[arXiv:2108.06285v2, Theorem 1.3, p. 2](https://arxiv.org/pdf/2108.06285v2#page=2). -/
public theorem sq_eq_of_diagonal_rankOne_charpoly (a b v : Fin n → ℝ) (ha : StrictMono a)
    (hp : (diagonal a + vecMulVec v v).charpoly = ∏ j, (X - C (b j))) (i : Fin n) :
    v i ^ 2 = (b i - a i) * ∏ j ∈ univ.erase i, ((a i - b j) / (a i - a j)) := by
  have h := congrArg (Polynomial.eval (a i)) hp
  simp only [eval_update, eval_prod, eval_sub, eval_X, eval_C] at h
  exact neg_inj.mp (mul_right_cancel₀ (den_ne ha i) (h.trans (weight_scale b ha i).symm))

/-- **Unique nonnegative rank-one update realizing a weakly interlacing spectrum.**

Let $a_1<\cdots<a_n$ be real numbers and $D=\operatorname{diag}(a_1,\ldots,a_n)$. Suppose the
real target eigenvalues satisfy $a_i\le b_i$ for every $i$ and $b_i\le a_{i+1}$ for $i<n$.
There is exactly one vector $v$ with nonnegative coordinates for which $D+vv^{\mathsf T}$ has
characteristic polynomial $\prod_i(X-b_i)$. Thus the target eigenvalues occur with multiplicity;
endpoint equalities and repeated target eigenvalues are allowed.

Source: R. S. Leite and C. Tomei, *The geometry of spectral interlacing*, Journal of Mathematical
Analysis and Applications 517 (2023), no. 1, Article 126605
([DOI](https://doi.org/10.1016/j.jmaa.2022.126605)), read in
[arXiv:2108.06285v2, Theorem 1.3, p. 2](https://arxiv.org/pdf/2108.06285v2#page=2).
This is the bijectivity part of the source's map $F$, in the standard eigenbasis for a real
diagonal matrix. The residue and interpolation proof is given here; no topological or smooth
claim is made. -/
public theorem existsUnique_nonneg_rankOne_of_interlacing (a b : Fin n → ℝ) (ha : StrictMono a)
    (hlo : ∀ i, a i ≤ b i) (hhi : ∀ i j : Fin n, j.val = i.val + 1 → b i ≤ a j) :
    ∃! v : Fin n → ℝ, (∀ i, 0 ≤ v i) ∧
      (diagonal a + vecMulVec v v).charpoly = ∏ j, (X - C (b j)) := by
  let v := fun i ↦ Real.sqrt (weight a b i)
  have hv (i) : v i ^ 2 = weight a b i :=
    Real.sq_sqrt (weight_nonneg ha hlo (gap_of_adjacent a b ha hhi) i)
  refine ⟨v, ⟨fun _ ↦ Real.sqrt_nonneg _, charpoly_eq_prod_X_sub_C_of_eval a b ha _ ?_⟩, ?_⟩
  · intro i
    rw [eval_update, hv, weight_scale b ha i]
  · rintro w ⟨hw, hpoly⟩
    funext i
    change w i = Real.sqrt (weight a b i)
    have he : weight a b i = w i ^ 2 := (sq_eq_of_diagonal_rankOne_charpoly a b w ha hpoly i).symm
    rw [he, Real.sqrt_sq (hw i)]

end Matrix
