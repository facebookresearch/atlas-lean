/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.MeanInequalities
import MathlibExt.LinearAlgebra.LidskiiInequality
import MathlibExt.LinearAlgebra.Matrix.MajorizationPermutations

/-!
# Fiedler's determinant bounds for the sum of positive semidefinite matrices

The trace-norm form of Lidskii's inequality, applied after arbitrary scalar translations,
controls every subset sum of eigenvalues. Weighted AM–GM converts the resulting two
majorizations into product bounds without assuming positive determinants.
-/

public section

open Matrix Finset Polynomial
open scoped ComplexOrder

namespace Matrix
namespace Fiedler

private abbrev Maj {n : ℕ} (x y : Fin n → ℝ) :=
  (∑ i, x i = ∑ i, y i) ∧ ∀ s : Finset (Fin n), ∃ t : Finset (Fin n),
    t.card = s.card ∧ ∑ i ∈ s, x i ≤ ∑ i ∈ t, y i

private lemma prod_of_maj {n : ℕ} {x y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) (h : Maj x y) :
    ∏ i, y i ≤ ∏ i, x i := by
  classical
  obtain ⟨w, hw, tot, eq⟩ :=
    MathlibExt.LinearAlgebra.Matrix.MajorizationWanted.majorize_iff_exists_sum_perm.mp h
  have coord (i) : x i = ∑ σ, w σ * y (σ i) := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, permMatrix_mulVec,
      Function.comp_apply] using congrFun eq i
  have power (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
      (∏ i ∈ s, y (σ i)) ^ w σ = ∏ i ∈ s, y (σ i) ^ w σ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha, Real.mul_rpow (hy _) (prod_nonneg fun i _ ↦ hy _), ih]
  calc
    _ = ∏ σ, (∏ i, y i) ^ w σ := by
      rw [← Real.rpow_sum_of_nonneg (prod_nonneg fun i _ ↦ hy i) (fun σ _ ↦ hw σ), tot,
        Real.rpow_one]
    _ = ∏ σ, ∏ i, y (σ i) ^ w σ := prod_congr rfl fun σ _ ↦ by
      rw [← power σ univ, Equiv.prod_comp]
    _ = ∏ i, ∏ σ, y (σ i) ^ w σ := prod_comm
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun i _ ↦ prod_nonneg fun σ _ ↦ Real.rpow_nonneg (hy _) _)
      intro i _; rw [coord]
      exact Real.geom_mean_le_arith_mean_weighted univ _ _ (fun σ _ ↦ hw σ) tot (fun σ _ ↦ hy _)

private def initialRows {n : ℕ} (s : Finset (Fin n)) := univ.filter (fun i : Fin n ↦ i.val < s.card)

private lemma card_prefix {n : ℕ} (s : Finset (Fin n)) : (initialRows s).card = s.card := by
  have h : s.card ≤ n := by simpa using s.card_le_univ
  let e := Fin.castLEEmb h
  have eq : initialRows s = univ.map e := by
    ext i; simp only [initialRows, mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j,hj⟩ ↦ hj ▸ j.prop⟩
  rw [eq, card_map, card_univ, Fintype.card_fin]

private lemma signed_sum {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) :
    (∑ i, if i ∈ s then x i - t else t - x i) =
      2 * (∑ i ∈ s, x i) - (∑ i, x i) + ((n : ℝ) - 2 * s.card) * t := by
  have e (i : Fin n) : (if i ∈ s then x i - t else t - x i) =
      (if i ∈ s then 2 * (x i - t) else 0) + (t - x i) := by split <;> ring
  simp_rw [e]; rw [sum_add_distrib, ← sum_filter]; simp only [filter_mem_eq_inter, univ_inter,
    ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

-- Evaluate the translated absolute-value inequality at the first excluded entry of y.
private lemma prefix_bound {n : ℕ} {x y : Fin n → ℝ} (hy : Antitone y)
    (total : ∑ i, x i = ∑ i, y i)
    (absBound : ∀ t : ℝ, ∑ i, |x i - t| ≤ ∑ i, |y i - t|) (s : Finset (Fin n)) :
    ∑ i ∈ s, x i ≤ ∑ i ∈ initialRows s, y i := by
  by_cases small : s.card < n
  · let cut : Fin n := ⟨s.card, small⟩
    let t := y cut
    have l (i : Fin n) : (if i ∈ s then x i - t else t - x i) ≤ |x i - t| := by
      split
      · exact le_abs_self _
      · rw [abs_sub_comm]; exact le_abs_self _
    have r (i : Fin n) : |y i - t| = if i ∈ initialRows s then y i - t else t - y i := by
      split_ifs with hi
      · exact abs_of_nonneg (sub_nonneg.mpr (hy (le_of_lt (mem_filter.mp hi).2)))
      · have ge : cut ≤ i := by
          change s.card ≤ i.val; simpa [initialRows] using hi
        rw [abs_of_nonpos (sub_nonpos.mpr (hy ge)), neg_sub]
    have bound := (sum_le_sum (fun i _ ↦ l i)).trans (absBound t)
    simp_rw [r] at bound; rw [signed_sum, signed_sum, card_prefix, total] at bound; linarith
  · have full : s.card = Fintype.card (Fin n) := by
      have := s.card_le_univ; rw [Fintype.card_fin] at *; omega
    rw [(initialRows s).eq_univ_of_card ((card_prefix s).trans full), s.eq_univ_of_card full, total]

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev D (a : I → ℝ) : Matrix I I ℂ := diagonal (fun i ↦ (a i : ℂ))
private abbrev reflMat (A : Matrix I I ℂ) (t : ℝ) := D (fun _ : I ↦ t) - A
omit [Fintype I] in
private lemma refl_herm {A : Matrix I I ℂ} (h : A.IsHermitian) (t : ℝ) :
    (reflMat A t).IsHermitian :=
  (isHermitian_diagonal_of_self_adjoint _ (by ext; simp)).sub h

private lemma ordered {H : Matrix I I ℂ} (h : H.IsHermitian)
    (a : Fin (Fintype.card I) → ℝ) (ha : Antitone a)
    (ch : H.charpoly = ∏ i, (X - C (a i : ℂ))) : h.eigenvalues₀ = a := by
  classical
  have hr : H.charpoly.roots = Multiset.map ((RCLike.ofReal : ℝ → ℂ) ∘ a) univ.val := by
    rw [ch, roots_prod]
    · simp
    · simp [prod_ne_zero_iff, X_sub_C_ne_zero]
  rw [← List.ofFn_inj, ← h.sort_roots_charpoly_eq_eigenvalues₀]
  simp_rw [hr, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
    RCLike.ofReal_re, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise; simpa only [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    using ha.sortedGE_ofFn

private lemma sum_rev {n : ℕ} (f : Fin n → ℝ) : (∑ i : Fin n, f i.rev) = ∑ i, f i :=
  Equiv.sum_comp Fin.revPerm f

private lemma reflected {A : Matrix I I ℂ} (h : A.IsHermitian) (t : ℝ) :
    (refl_herm h t).eigenvalues₀ = fun i ↦ t - h.eigenvalues₀ i.rev := by
  classical
  apply ordered _ _ (fun _ _ hij ↦
    sub_le_sub_left (h.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)) t)
  let u := Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary
  have hc : u (D fun _ : I ↦ t) = D (fun _ : I ↦ t) := by
    exact u.toAlgEquiv.commutes (t : ℂ)
  have eq : reflMat A t = u (D fun i ↦ t - h.eigenvalues i) := by
    have e : D (fun i ↦ t - h.eigenvalues i) = D (fun _ ↦ t) - D h.eigenvalues := by
      rw [diagonal_sub]; simp [D, Complex.ofReal_sub]
    rw [e, map_sub, hc]; exact congrArg (D (fun _ ↦ t) - ·) h.spectral_theorem
  rw [eq]; dsimp only [u, D]
  rw [Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← Matrix.mul_assoc]
  simp only [Unitary.coe_star_mul_self, Matrix.one_mul, charpoly_diagonal]
  let p := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I)) :
    Fin (Fintype.card I) ≃ I).symm
  change (∏ i, (X - C ((t - h.eigenvalues₀ (p i) : ℝ) : ℂ))) = _
  rw [p.prod_comp (fun i ↦ X - C ((t - h.eigenvalues₀ i : ℝ) : ℂ))]
  exact (Equiv.prod_comp Fin.revPerm (fun i ↦ X - C ((t - h.eigenvalues₀ i : ℝ) : ℂ))).symm

private lemma trace_spec {A : Matrix I I ℂ} (h : A.IsHermitian) :
    ∑ i, h.eigenvalues₀ i = A.trace.re := by
  change _ = RCLike.re A.trace
  rw [h.trace_eq_sum_eigenvalues, map_sum]; simp only [RCLike.ofReal_re]
  exact ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm.sum_comp h.eigenvalues₀).symm

private lemma same_spec {A B : Matrix I I ℂ} (e : A = B) (ha : A.IsHermitian)
    (hb : B.IsHermitian) : ha.eigenvalues₀ = hb.eigenvalues₀ := by subst B; rfl

private lemma rev_prefix {A B : Matrix I I ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (s : Finset (Fin (Fintype.card I))) :
    (∑ i ∈ s, (ha.eigenvalues₀ i + hb.eigenvalues₀ i.rev)) ≤
      ∑ i ∈ initialRows s, (ha.add hb).eigenvalues₀ i := by
  let a := ha.eigenvalues₀; let b := hb.eigenvalues₀; let c := (ha.add hb).eigenvalues₀
  apply prefix_bound (ha.add hb).eigenvalues₀_antitone
  · rw [sum_add_distrib, sum_rev _, trace_spec, trace_spec, trace_spec, trace_add,
      Complex.add_re]
  · intro t
    have q := MathlibExt.LinearAlgebra.LidskiiInequalityWanted.LinearAlgebra.lidskii_inequality
      ha (refl_herm hb t) (p := 1) le_rfl
    simp only [Real.rpow_one] at q
    have eq : reflMat B t - A = reflMat (A + B) t := by dsimp [reflMat]; abel
    have HR (i) : ((refl_herm hb t).sub ha).eigenvalues₀ i = t - c i.rev := by
      rw [same_spec eq _ (refl_herm (ha.add hb) t), reflected]
    simp_rw [reflected hb t, HR] at q
    have e (i) : a i - (t - b i.rev) = a i + b i.rev - t := by ring
    change (∑ i : Fin (Fintype.card I), |a i - (t - b i.rev)|) ≤
      ∑ i : Fin (Fintype.card I), |t - c i.rev| at q
    simpa only [e, abs_sub_comm t, sum_rev (fun i ↦ |c i - t|)] using q

private lemma nonneg_spec {A : Matrix I I ℂ} (h : A.PosSemidef) (i) :
    0 ≤ h.isHermitian.eigenvalues₀ i := by
  let p := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I)) :
    Fin (Fintype.card I) ≃ I)
  simpa only [IsHermitian.eigenvalues, Equiv.symm_apply_apply, p] using h.eigenvalues_nonneg (p i)

private lemma det_spec {A : Matrix I I ℂ} (h : A.IsHermitian) :
    A.det.re = ∏ i, h.eigenvalues₀ i := by
  rw [h.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
  change RCLike.re (RCLike.ofReal _ : ℂ) = _; rw [RCLike.ofReal_re]
  exact (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.prod_comp h.eigenvalues₀

end Fiedler

open Fiedler in
/-- **Fiedler's determinant bounds.** Let $a_i,b_i$ be the eigenvalues of Hermitian positive
semidefinite matrices $A,B$ in decreasing order, with multiplicity. Then
$\prod_i(a_i+b_i)\leq\det(A + B)\leq\prod_i(a_i+b_{n+1-i})$ (one-based indices).

Source: S. Flaxman, A. G. Wilson, D. B. Neill, H. Nickisch and A. J. Smola,
*Fast Kronecker Inference in Gaussian Processes with non-Gaussian Likelihoods*, ICML 2015,
PMLR 37, 607–616, [§6.3, (18), p. 610](https://proceedings.mlr.press/v37/flaxman15.pdf),
attributing the bounds to M. Fiedler (1971). Their lists are in increasing order. -/
theorem det_add_fiedler_bounds {I : Type*} [Fintype I] [DecidableEq I] {A B : Matrix I I ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    let a := ha.isHermitian.eigenvalues₀
    let b := hb.isHermitian.eigenvalues₀
    (∏ i, (a i + b i)) ≤ (A + B).det.re ∧ (A + B).det.re ≤ ∏ i, (a i + b i.rev) := by
  classical
  intro a b; let c := (ha.isHermitian.add hb.isHermitian).eigenvalues₀
  have total : ∑ i, c i = (∑ i, a i) + ∑ i, b i := by
    simp only [a, b, c, trace_spec, trace_add, Complex.add_re]
  have neg : reflMat A 0 = -A := by simp [reflMat, D]
  have recover : A + B + reflMat A 0 = B := by rw [neg]; abel
  have diff (s : Finset (Fin (Fintype.card I))) :
      (∑ i ∈ s, (c i - a i)) ≤ ∑ i ∈ initialRows s, b i := by
    have h := rev_prefix (ha.isHermitian.add hb.isHermitian) (refl_herm ha.isHermitian 0) s
    rw [same_spec recover _ hb.isHermitian, reflected ha.isHermitian 0] at h
    simpa only [zero_sub, Fin.rev_rev, sub_eq_add_neg, zero_add, c, a, b] using h
  rw [det_spec (ha.isHermitian.add hb.isHermitian)]
  constructor
  · apply prod_of_maj (fun i ↦ add_nonneg (nonneg_spec ha i) (nonneg_spec hb i))
    constructor
    · simpa only [sum_add_distrib] using total
    · intro s; refine ⟨initialRows s, card_prefix s, ?_⟩
      have ha' := prefix_bound ha.isHermitian.eigenvalues₀_antitone rfl (fun _ ↦ le_rfl) s
      have d := diff s; rw [sum_sub_distrib] at d; rw [sum_add_distrib]; dsimp [a] at *; linarith
  · apply prod_of_maj (fun i ↦ nonneg_spec (ha.add hb) i)
    constructor
    · rw [sum_add_distrib, sum_rev _]; exact total.symm
    · intro s; exact ⟨initialRows s, card_prefix s, rev_prefix ha.isHermitian hb.isHermitian s⟩

open Fiedler in
/-- **Attainment of both determinant bounds at fixed spectra.** For any two Hermitian positive
semidefinite matrices there are diagonal positive semidefinite matrices with the same two
characteristic polynomials realizing the lower and upper endpoints: pair their decreasing
eigenvalue lists in the same order or in opposite orders, respectively.

Source: T.-Y. Tam and M. C. Thompson, *Determinants of sum of orbits under compact Lie group*,
Linear Algebra Appl. 436 (2012), 1644–1650, DOI 10.1016/j.laa.2011.06.020,
[author's version](https://webhome.auburn.edu/~tamtiny/Det12.pdf), Theorem 1.1, p. 1,
attributing the permutation endpoint theorem to Fiedler. The diagonal witnesses below realize
the two ordered products in the positive semidefinite case. -/
theorem exists_diagonal_det_add_fiedler_endpoints {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    let a := ha.isHermitian.eigenvalues₀
    let b := hb.isHermitian.eigenvalues₀
    ∃ (P L U : Matrix I I ℂ), P.IsDiag ∧ L.IsDiag ∧ U.IsDiag ∧
      P.PosSemidef ∧ L.PosSemidef ∧ U.PosSemidef ∧
      P.charpoly = A.charpoly ∧ L.charpoly = B.charpoly ∧ U.charpoly = B.charpoly ∧
      (P + L).det.re = (∏ i, (a i + b i)) ∧ (P + U).det.re = ∏ i, (a i + b i.rev) := by
  classical
  intro a b
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I)) :
    Fin (Fintype.card I) ≃ I).symm
  let f := e.trans Fin.revPerm
  have poly (z : Fin (Fintype.card I) → ℝ) (g : I ≃ Fin (Fintype.card I)) :
      (D (z ∘ g)).charpoly = ∏ i, (X - C (z i : ℂ)) := by
    rw [charpoly_diagonal]; exact g.prod_comp (fun i ↦ X - C (z i : ℂ))
  have psd (z : I → ℝ) (hz : ∀ i, 0 ≤ z i) : (D z).PosSemidef :=
    PosSemidef.diagonal (fun i ↦ by simpa using hz i)
  have cp {H : Matrix I I ℂ} (h : H.IsHermitian) :
      H.charpoly = ∏ i, (X - C (h.eigenvalues₀ i : ℂ)) :=
    h.charpoly_eq.trans (e.prod_comp (fun i ↦ X - C (h.eigenvalues₀ i : ℂ)))
  have det (z : Fin (Fintype.card I) → ℝ) :
      (D (a ∘ e) + D (z ∘ e)).det.re = ∏ i, (a i + z i) := by
    rw [diagonal_add, det_diagonal]
    change (∏ i, ((a (e i) : ℂ) + (z (e i) : ℂ))).re = _
    simp only [← Complex.ofReal_add, ← Complex.ofReal_prod, Complex.ofReal_re]
    exact e.prod_comp (fun i ↦ a i + z i)
  exact ⟨D (a ∘ e), D (b ∘ e), D (b ∘ f), isDiag_diagonal _, isDiag_diagonal _,
    isDiag_diagonal _, psd _ (fun i ↦ nonneg_spec ha _), psd _ (fun i ↦ nonneg_spec hb _),
    psd _ (fun i ↦ nonneg_spec hb _), (poly a e).trans (cp ha.isHermitian).symm,
    (poly b e).trans (cp hb.isHermitian).symm, (poly b f).trans (cp hb.isHermitian).symm,
    det b, det (fun i ↦ b i.rev)⟩

end Matrix
