/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Analysis.Matrix.Order
import Mathlib.GroupTheory.Perm.Fin

/-!
# Marcus's permanent inequality and a one-index deletion bound

Expanding the permanent twice isolates the contribution of permutations fixing a chosen index.
The remaining sum is a quadratic form in the bordering entries, whose matrix consists of
permanental minors. Its positivity follows by symmetrizing an entrywise product of positive
semidefinite matrices. Individual permutation summands need not be positive.
-/

public section

open Matrix Equiv Finset
open scoped Matrix ComplexOrder

namespace Matrix
namespace Marcus

private lemma per_equiv {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix J J ℂ) (e : I ≃ J) : (A.submatrix e e).permanent = A.permanent := by
  unfold permanent
  apply Fintype.sum_equiv (Equiv.permCongr e)
  intro σ; apply Fintype.prod_equiv e; intro i; simp [submatrix_apply, Equiv.permCongr_apply]

private lemma expand_col {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    A.permanent = ∑ r, A r 0 * (A.submatrix r.succAbove Fin.succ).permanent := by
  classical
  cases n with
  | zero =>
    let _ : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    simp [permanent_isEmpty]
  | succ n =>
    unfold permanent
    rw [← Equiv.Perm.decomposeFin'.symm.sum_comp (fun σ ↦ ∏ i, A (σ i) i), Fintype.sum_prod_type]
    apply sum_congr rfl; intro r _; rw [Finset.mul_sum]; apply sum_congr rfl; intro σ _
    rw [Fin.prod_univ_succ]; simp only [Perm.decomposeFin'_symm, Perm.decomposeFin'Symm_zero,
      Perm.decomposeFin'Symm_succ, submatrix_apply]

private lemma expand_row {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    A.permanent = ∑ c, A 0 c * (A.submatrix Fin.succ c.succAbove).permanent := by
  simpa only [permanent_transpose, transpose_apply, ← transpose_submatrix] using expand_col Aᵀ

-- Products of entries with independently chosen indices are positive semidefinite kernels,
-- by the Schur product theorem. The empty product is the all-ones kernel, not the identity.
private lemma product_kernel {V T K : Type*} (A : Matrix V V ℂ) (h : A.PosSemidef)
    (v : K → T → V) (s : Finset K) : (of fun i j ↦ ∏ k ∈ s, A (v k i) (v k j)).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [vecMulVec, Pi.star_def] using posSemidef_vecMulVec_self_star (fun _ : T ↦ (1 : ℂ))
  | insert k s hk ih =>
    simp only [prod_insert hk]
    exact (h.submatrix (v k)).hadamard ih

private lemma kernel {V T K : Type*} [Finite T] [Fintype K] [DecidableEq K]
    (A : Matrix V V ℂ) (h : A.PosSemidef) (v : T → K → V) :
    (of fun i j ↦ (A.submatrix (v i) (v j)).permanent).PosSemidef := by
  classical
  let _ := Fintype.ofFinite T
  let G := Equiv.Perm K
  let H : Matrix (T × G) (T × G) ℂ := of fun x y ↦ ∏ k, A (v x.1 (x.2 k)) (v y.1 (y.2 k))
  let C : Matrix T T ℂ := of fun i j ↦ (A.submatrix (v i) (v j)).permanent
  have hh : H.PosSemidef := product_kernel A h (fun k (x : T × G) ↦ v x.1 (x.2 k)) univ
  let S : Matrix (T × G) T ℂ := of fun x i ↦ if x.1 = i then 1 else 0
  have row (i j : T) (τ : G) : ∑ σ : G, H (i, σ) (j, τ) = C i j :=
    permanent_permute_rows τ (A.submatrix (v i) (v j))
  have left (i : T) (y : T × G) : (Sᴴ * H) i y = ∑ σ : G, H (i, σ) y := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [S, conjTranspose_apply]
    · intro k _ hk; simp [S, conjTranspose_apply, hk]
    · simp
  have eq : Sᴴ * H * S = (Fintype.card G : ℂ) • C := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [S, left, row, mul_ite, nsmul_eq_mul]
  have pos := hh.conjTranspose_mul_mul_same S
  rw [eq] at pos
  have card : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have nn : 0 ≤ (Fintype.card G : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  simpa only [smul_smul, inv_mul_cancel₀ card, one_smul] using pos.smul nn

private lemma first {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (h : A.PosSemidef) :
    A 0 0 * (A.submatrix Fin.succ Fin.succ).permanent ≤ A.permanent := by
  cases n with
  | zero =>
    let _ : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    simp [permanent_isEmpty]
  | succ n =>
    let B := A.submatrix Fin.succ Fin.succ
    let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      of fun r c ↦ (B.submatrix r.succAbove c.succAbove).permanent
    let x (r : Fin (n + 1)) := A 0 r.succ
    have hh : H.PosSemidef := kernel B (h.submatrix _) (fun r : Fin (n + 1) ↦ r.succAbove)
    have hx (r) : star (x r) = A r.succ 0 := h.isHermitian.apply ..
    have minor (r : Fin (n + 1)) : (A.submatrix r.succ.succAbove Fin.succ).permanent =
        ∑ c, x c * H r c := by
      rw [expand_row]; apply sum_congr rfl; intro c _
      simp only [submatrix_apply, Fin.succ_succAbove_zero, x, H, of_apply]
      congr 2; ext i j; simp [B, Fin.succ_succAbove_succ]
    rw [expand_col A, Fin.sum_univ_succ, Fin.succAbove_zero]
    apply le_add_of_nonneg_right
    convert hh.dotProduct_mulVec_nonneg x using 1
    simp only [minor, dotProduct, Matrix.mulVec, Pi.star_apply, hx]; apply sum_congr rfl
    intro r _; congr 1; apply sum_congr rfl; intro c _; ring

private lemma all_diag (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (h : A.PosSemidef) :
    ∏ i, A i i ≤ A.permanent := by
  induction n with
  | zero => simp [permanent_isEmpty]
  | succ n ih =>
    rw [Fin.prod_univ_succ]; exact (mul_le_mul_of_nonneg_left
      (ih (A.submatrix Fin.succ Fin.succ) (h.submatrix _))
      (h.diag_nonneg (i := 0))).trans (first A h)

end Marcus

open Marcus in
/-- **Marcus's permanent analogue of Hadamard's inequality.** If $A$ is complex Hermitian
positive semidefinite, then $\prod_j a_{jj}\leq\operatorname{per}(A)$. Diagonal matrices
attain equality, and no invertibility hypothesis is needed.

Source: F. Zhang, *An update on a few permanent conjectures*, Special Matrices 4 (2016),
305–316, [DOI](https://doi.org/10.1515/spma-2016-0030); read in
[arXiv:1608.02844v1](https://arxiv.org/pdf/1608.02844v1), pp. 2–3, (4), attributing
the bound to M. Marcus (1963). The empty product is included here. -/
theorem PosSemidef.prod_diag_le_permanent {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (h : A.PosSemidef) : ∏ j, A j j ≤ A.permanent := by
  let e := (Fintype.equivFin I).symm
  have b := all_diag _ (A.submatrix e e) (h.submatrix e)
  simpa only [submatrix_apply, per_equiv, e.prod_comp (fun j ↦ A j j)] using b

open Marcus in
/-- **Singleton-block permanent bound.** For a complex Hermitian positive semidefinite matrix
$A$ and any index $i$, let $B$ be obtained by deleting row and column $i$. Then
$\prod_j a_{jj}\leq a_{ii}\operatorname{per}(B)\leq\operatorname{per}(A)$. Both inequalities
are equalities for diagonal $A$.

Source: F. Zhang, *An update on a few permanent conjectures*, Special Matrices 4 (2016),
305–316, [DOI](https://doi.org/10.1515/spma-2016-0030); read in
[arXiv:1608.02844v1](https://arxiv.org/pdf/1608.02844v1), p. 3, (4)–(5). The upper bound
specializes Lieb's two-block inequality (1966) to one singleton block; the lower one applies
Marcus's product bound (1963) to the complementary block. -/
theorem PosSemidef.permanent_delete_bounds {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (h : A.PosSemidef) (i : I) :
    let B : Matrix {j // j ≠ i} {j // j ≠ i} ℂ := A.submatrix Subtype.val Subtype.val
    (∏ j, A j j) ≤ A i i * B.permanent ∧ A i i * B.permanent ≤ A.permanent := by
  classical
  intro B
  let R := {j // j ≠ i}
  let p := (Fintype.equivFin R).symm
  let e := (finSuccEquiv (Fintype.card R)).trans (p.optionCongr.trans (Equiv.optionSubtypeNe i))
  have e0 : e 0 = i := by simp [e]; rfl
  have es (j) : e (Fin.succ j) = (p j).val := by simp [e]; rfl
  have b := first (A.submatrix e e) (h.submatrix _)
  have same : (A.submatrix e e).submatrix Fin.succ Fin.succ = B.submatrix p p := by
    ext j k; simp only [submatrix_apply, es]; rfl
  constructor
  · rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j ↦ A j j) i]
    exact mul_le_mul_of_nonneg_left ((h.submatrix (fun j : R ↦ j.val)).prod_diag_le_permanent)
      h.diag_nonneg
  · simpa only [same, per_equiv, submatrix_apply, e0] using b

end Matrix
