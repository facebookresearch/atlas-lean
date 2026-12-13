/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Carlitz–Levine determinant–permanent identity

A rank-at-most-two matrix with no zero entries has, after diagonal rescaling, the form
$a_i+b_j$. Its entrywise reciprocal is therefore a rescaling of a Cauchy matrix. Borchardt's
determinant identity for the latter follows by polynomial interpolation.
-/

open Finset Polynomial Equiv

namespace Matrix.CarlitzLevine

private abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private def sq {n : ℕ} (A : Sq n) : Sq n := fun i j ↦ A i j ^ 2

private def good {n : ℕ} (A : Sq n) := (sq A).det = A.det * A.permanent

private noncomputable def cauchy {n : ℕ} (a b : Fin n → ℂ) : Sq n := fun i j ↦ (a i + b j)⁻¹

private lemma perm_col {n : ℕ} (A : Sq (n + 1)) :
    A.permanent = ∑ i, A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  cases n with
  | zero => simp [Matrix.permanent_isEmpty]
  | succ n =>
    rw [permanent, ← Equiv.Perm.decomposeFin'.symm.sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin'_symm, Equiv.Perm.decomposeFin'Symm_zero,
      Equiv.Perm.decomposeFin'Symm_succ, permanent, mul_sum, submatrix_apply]

private lemma linpoly {n : ℕ} (p : Fin n → ℂ[X]) (c : Fin n → ℂ) (m : ℕ)
    (h : ∀ i, (p i).natDegree ≤ m) :
    (∑ i, C (c i) * p i).natDegree ≤ m :=
  natDegree_sum_le_of_forall_le univ _ fun i _ ↦ (natDegree_C_mul_le ..).trans (h i)

private lemma core {n : ℕ} (a b : Fin n → ℂ) (nz : ∀ i j, a i + b j ≠ 0) : good (cauchy a b) := by
  classical
  induction n with
  | zero => simp [good, Matrix.det_isEmpty, permanent_isEmpty]
  | succ n ih =>
    let A := cauchy a b
    change (sq A).det = A.det * A.permanent
    by_cases ha : Function.Injective a
    swap
    · obtain ⟨i, j, hij, hn⟩ := Function.not_injective_iff.mp ha
      have e : A i = A j := by funext k; simp [A, cauchy, hij]
      have e' : sq A i = sq A j := by funext k; simp [sq, e]
      exact (det_zero_of_row_eq hn e').trans (by rw [det_zero_of_row_eq hn e, zero_mul])
    by_cases hb : Function.Injective b
    swap
    · obtain ⟨i, j, hij, hn⟩ := Function.not_injective_iff.mp hb
      have e : Aᵀ i = Aᵀ j := by funext k; simp [A, cauchy, transpose_apply, hij]
      have e' : (sq A)ᵀ i = (sq A)ᵀ j := by
        funext k; exact congrArg (· ^ 2) (congrFun e k)
      exact (det_zero_of_column_eq (M := sq A) hn (congrFun e')).trans (by
        rw [det_zero_of_column_eq (M := A) hn (congrFun e), zero_mul])
    -- The cofactor matrices away from column zero are constant as its parameter varies.
    let M := fun i : Fin (n + 1) ↦ A.submatrix i.succAbove Fin.succ
    let c := fun i : Fin (n + 1) ↦ (-1 : ℂ) ^ i.val * (M i).det
    let d := fun i : Fin (n + 1) ↦ (M i).permanent
    let e := fun i : Fin (n + 1) ↦ (-1 : ℂ) ^ i.val * (sq (M i)).det
    have eq (i) : e i = c i * d i := by
      have h := ih (a ∘ i.succAbove) (b ∘ Fin.succ) (fun j k ↦ nz _ _)
      change (sq (M i)).det = (M i).det * (M i).permanent at h
      dsimp only [e, c, d]; rw [h, mul_assoc]
    let q := fun i : Fin (n + 1) ↦ ∏ j ∈ univ.erase i, (X + C (a j))
    let F := (∑ i, C (e i) * (q i) ^ 2) - (∑ i, C (c i) * q i) * (∑ i, C (d i) * q i)
    have deg (i) : (q i).natDegree ≤ n := (natDegree_prod_le ..).trans (by simp)
    have degF : F.natDegree ≤ 2 * n := by
      apply (natDegree_sub_le _ _).trans; apply max_le
      · exact linpoly _ e _ fun i ↦ natDegree_pow_le_of_le 2 (deg i)
      · exact (natDegree_mul_le_of_le (linpoly q c n deg) (linpoly q d n deg)).trans (by omega)
    have evalF (z : ℂ) : F.eval z = (∑ i, e i * ((q i).eval z) ^ 2) -
        (∑ i, c i * (q i).eval z) * (∑ i, d i * (q i).eval z) := by simp [F, eval_finsetSum]
    have pole (j : Fin (n + 1)) : F.eval (-a j) = 0 := by
      have van (i : Fin (n + 1)) (hi : i ≠ j) : (q i).eval (-a j) = 0 := by
        simp only [q, eval_prod, eval_add, eval_X, eval_C]
        exact prod_eq_zero (mem_erase.mpr ⟨hi.symm, mem_univ _⟩) (neg_add_cancel _)
      rw [evalF, sum_eq_single j (fun i _ hi ↦ by simp [van i hi]) (by simp),
        sum_eq_single j (fun i _ hi ↦ by simp [van i hi]) (by simp),
        sum_eq_single j (fun i _ hi ↦ by simp [van i hi]) (by simp), eq]; ring
    let B := fun z : ℂ ↦ A.updateCol 0 (fun i ↦ (a i + z)⁻¹)
    let D := fun z : ℂ ↦ ∏ j, (z + a j)
    have atpoint (z : ℂ) (h : ∀ i, a i + z ≠ 0) :
        F.eval z = (D z) ^ 2 * ((sq (B z)).det - (B z).det * (B z).permanent) := by
      have qeval (i) : (q i).eval z = D z * (a i + z)⁻¹ := by
        simp only [q, eval_prod, eval_add, eval_X, eval_C]
        rw [show D z = (∏ j ∈ univ.erase i, (z + a j)) * (a i + z) by
          rw [add_comm (a i), prod_erase_mul _ _ (mem_univ _)]]
        rw [mul_assoc, mul_inv_cancel₀ (h i), mul_one]
      have minor (i : Fin (n + 1)) : (B z).submatrix i.succAbove Fin.succ = M i := by
        ext j k; simp [B, M, submatrix_apply]
      have minor2 (i : Fin (n + 1)) : (sq (B z)).submatrix i.succAbove Fin.succ = sq (M i) := by
        ext j k; exact congrArg (· ^ 2) (congrFun (congrFun (minor i) j) k)
      have det (f : Fin (n + 1) → ℂ) (w : ℂ) (r : Fin (n + 1) → ℂ) :
          (∑ i, f i * (w * r i)) = w * ∑ i, f i * r i := by
        rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      let r := fun i ↦ (a i + z)⁻¹
      have he₁ : (B z).det = ∑ i, c i * r i := by
        rw [Matrix.det_succ_column_zero]; apply sum_congr rfl; intro i _
        rw [minor]; change (-1 : ℂ) ^ i.val * r i * (M i).det = _; dsimp only [c]; ring
      have he₂ : (B z).permanent = ∑ i, d i * r i := by
        rw [perm_col]; apply sum_congr rfl; intro i _; rw [minor]; exact mul_comm _ _
      have he₃ : (sq (B z)).det = ∑ i, e i * (r i) ^ 2 := by
        rw [Matrix.det_succ_column_zero]; apply sum_congr rfl; intro i _
        rw [minor2]; change (-1 : ℂ) ^ i.val * (r i) ^ 2 * (sq (M i)).det = _; dsimp only [e]; ring
      rw [evalF, he₁, he₂, he₃]; simp only [qeval, mul_pow]
      rw [det, det, det]; dsimp only [r]; ring
    have colRoot (i : Fin n) : F.eval (b i.succ) = 0 := by
      let Z := B (b i.succ)
      have hdup : Zᵀ 0 = Zᵀ i.succ := by funext k; simp [Z, B, A, cauchy, transpose_apply]
      have hdup2 : (sq Z)ᵀ 0 = (sq Z)ᵀ i.succ := by
        funext k; exact congrArg (· ^ 2) (congrFun hdup k)
      rw [atpoint _ (fun j ↦ nz j i.succ),
        det_zero_of_column_eq (M := sq Z) (Fin.succ_ne_zero i).symm (congrFun hdup2),
        det_zero_of_column_eq (M := Z) (Fin.succ_ne_zero i).symm (congrFun hdup)]; ring
    -- Column poles and the unchanged column parameters supply 2n+1 distinct roots.
    let points : Fin (n + 1) ⊕ Fin n → ℂ := Sum.elim (fun i ↦ -a i) (fun j ↦ b j.succ)
    have hinj : Function.Injective points := by
      rintro (i | i) (j | j) he
      · exact congrArg Sum.inl (ha (neg_injective he))
      · exact False.elim (nz i j.succ (by change -a i = b j.succ at he; rw [← he]; ring))
      · exact False.elim (nz j i.succ (by change b i.succ = -a j at he; rw [he]; ring))
      · exact congrArg Sum.inr (Fin.succ_injective _ (hb he))
    have ident := eq_zero_of_natDegree_lt_card_of_eval_eq_zero F hinj (fun k ↦ by
      cases k with | inl i => exact pole i | inr j => exact colRoot j)
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    have fac := atpoint (b 0) (fun i ↦ nz i 0)
    have B0 : B (b 0) = A := by ext i j; by_cases hj : j = 0 <;> simp [B, A, cauchy, hj]
    rw [ident, eval_zero, B0] at fac
    have hn : D (b 0) ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ by simpa [add_comm] using nz i 0
    exact sub_eq_zero.mp ((mul_eq_zero.mp fac.symm).resolve_left (pow_ne_zero _ hn))

private lemma rank_two {n : ℕ} (A : Sq n) (hr : A.rank ≤ 2) :
    ∃ x u y v : Fin n → ℂ, ∀ i j, A i j = x i * y j + u i * v j := by
  classical
  let S := Submodule.span ℂ (Set.range A.col)
  let w (j : Fin n) : S := ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  have gen {r : ℕ} (he : Module.finrank ℂ S = r) : ∃ X : Fin r → Fin n → ℂ,
      ∃ Y : Fin r → Fin n → ℂ, ∀ i j, A i j = ∑ k, X k i * Y k j := by
    let basis := Module.finBasisOfFinrankEq ℂ S he
    refine ⟨fun k ↦ (basis k).val, fun k j ↦ basis.repr (w j) k, ?_⟩
    intro i j
    have h := congrArg (fun z : S ↦ (z.val i)) (basis.sum_repr (w j))
    change (∑ k, basis.repr (w j) k • basis k : S).val i = A i j at h
    simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
      smul_eq_mul, mul_comm] using h.symm
  have r : Module.finrank ℂ S ≤ 2 := A.rank_eq_finrank_span_cols ▸ hr
  rcases (show Module.finrank ℂ S = 0 ∨ Module.finrank ℂ S = 1 ∨
    Module.finrank ℂ S = 2 by omega) with h | h | h
  · obtain ⟨X, Y, e⟩ := gen h; exact ⟨0, 0, 0, 0, fun i j ↦ by simpa using e i j⟩
  · obtain ⟨X, Y, e⟩ := gen h; exact ⟨X 0, 0, Y 0, 0, fun i j ↦ by simpa using e i j⟩
  · obtain ⟨X, Y, e⟩ := gen h
    exact ⟨X 0, X 1, Y 0, Y 1, fun i j ↦ by simpa [Fin.sum_univ_two] using e i j⟩

private def scale {n : ℕ} (r c : Fin n → ℂ) (A : Sq n) : Sq n := fun i j ↦ r i * A i j * c j

private lemma scale_det {n : ℕ} (r c : Fin n → ℂ) (A : Sq n) :
    (scale r c A).det = ((∏ i, r i) * (∏ j, c j)) * A.det := by
  have he : scale r c A = diagonal r * A * diagonal c := by
    ext i j; rw [mul_diagonal, Matrix.diagonal_mul]; rfl
  rw [he, Matrix.det_mul, Matrix.det_mul, det_diagonal, det_diagonal]; ring

private lemma scale_per {n : ℕ} (r c : Fin n → ℂ) (A : Sq n) :
    (scale r c A).permanent = ((∏ i, r i) * (∏ j, c j)) * A.permanent := by
  simp only [Matrix.permanent, mul_sum, scale, Finset.prod_mul_distrib]
  apply sum_congr rfl; intro σ _; rw [Equiv.prod_comp σ r]; ring

private lemma scale_good {n : ℕ} (r c : Fin n → ℂ) {A : Sq n} (h : good A) :
    good (scale r c A) := by
  have he : sq (scale r c A) = scale (fun i ↦ r i ^ 2) (fun j ↦ c j ^ 2) (sq A) := by
    ext i j; simp [sq, scale, mul_pow]
  unfold good at *; rw [he, scale_det, scale_det, scale_per, h]; simp only [Finset.prod_pow]; ring

private lemma finish {n : ℕ} (A : Sq n) (hr : A.rank ≤ 2) (nz : ∀ i j, A i j ≠ 0) :
    good (fun i j ↦ (A i j)⁻¹) := by
  classical
  cases isEmpty_or_nonempty (Fin n) with
  | inl he =>
    let B : Sq n := fun i j ↦ (A i j)⁻¹
    change (sq B).det = B.det * B.permanent
    rw [Matrix.det_isEmpty, Matrix.det_isEmpty, Matrix.permanent_isEmpty, one_mul]
  | inr he =>
    obtain ⟨x, u, y, v, fact⟩ := rank_two A hr
    -- One change of coordinates avoids all the row and column denominator zeros at once.
    let bad := (univ.image fun i ↦ -x i / u i) ∪ (univ.image fun j ↦ v j / y j)
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset bad
    let r := fun i ↦ x i + z * u i
    let c := fun j ↦ v j - z * y j
    have nr (i) : r i ≠ 0 := by
      intro zero
      by_cases hu : u i = 0
      · have hx : x i = 0 := by simpa [r, hu] using zero
        exact nz i (Classical.arbitrary _) (by rw [fact, hx, hu]; ring)
      · apply hz; apply mem_union_left; apply mem_image.mpr; refine ⟨i, mem_univ _, ?_⟩
        apply (div_eq_iff hu).mpr; change x i + z * u i = 0 at zero; linear_combination -zero
    have nc (j) : c j ≠ 0 := by
      intro zero
      by_cases hy : y j = 0
      · have hv : v j = 0 := by simpa [c, hy] using zero
        exact nz (Classical.arbitrary _) j (by rw [fact, hv, hy]; ring)
      · apply hz; apply mem_union_right; apply mem_image.mpr; refine ⟨j, mem_univ _, ?_⟩
        apply (div_eq_iff hy).mpr; exact sub_eq_zero.mp zero
    let a := fun i ↦ u i / r i
    let b := fun j ↦ y j / c j
    have express (i j) : A i j = r i * (a i + b j) * c j := by
      rw [fact]; dsimp only [a, b]; field_simp [nr, nc]; dsimp only [r, c]; ring
    have hab (i j) : a i + b j ≠ 0 := fun h ↦ nz i j (by rw [express, h, mul_zero, zero_mul])
    have e : (fun i j ↦ (A i j)⁻¹ : Sq n) =
        scale (fun i ↦ (r i)⁻¹) (fun j ↦ (c j)⁻¹) (cauchy a b) := by
      ext i j; rw [express]; simp only [scale, cauchy, _root_.mul_inv_rev]; ring
    rw [e]; exact scale_good _ _ (core a b hab)

/-- **The entrywise reciprocal of a rank-at-most-two matrix satisfies the Carlitz–Levine identity.**

Let $A$ be a square complex matrix of rank at most two, with every entry nonzero. Put
$B_{ij}=1/A_{ij}$. The determinant of the entrywise square of $B$ equals the product of its
determinant and its permanent:

$$\det\!\left((B_{ij}^2)_{ij}\right)=\det(B)\operatorname{per}(B).$$

The square is not a matrix product. Neither invertibility of $B$ nor distinct Cauchy
parameters are assumed.

Source: M. Ishikawa, H. Kawamuko and S. Okada, *A Pfaffian–Hafnian analogue of Borchardt's
identity*, Electronic Journal of Combinatorics 12 (2005), no. 1, Note 9,
[DOI](https://doi.org/10.37236/1976), read in
[arXiv:math/0408364v3](https://arxiv.org/pdf/math/0408364v3#page=6), Theorem 3.3, p. 6,
attributed there to L. Carlitz and J. Levine [3] (not read). The Cauchy specialization is
(1) and (3), p. 1. The empty case is proved here. -/
public theorem det_reciprocal_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hr : A.rank ≤ 2) (hne : ∀ i j, A i j ≠ 0) :
    let B : Matrix (Fin n) (Fin n) ℂ := fun i j ↦ (A i j)⁻¹
    (of fun i j ↦ (B i j) ^ 2).det = B.det * B.permanent := by
  exact finish A hr hne

end Matrix.CarlitzLevine
