/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import MathlibExt.Combinatorics.Enumerative.SchurCompositionRealRoots
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Pólya–Schur characterization of multiplier sequences

For nonnegative real weights, `multiplier_sequence_iff` characterizes preservation of splitting
over the reals by splitting of the binomial-weighted polynomials with roots on one side of zero.
Private helpers exclude positive roots for nonnegative coefficients and preserve splitting under
coefficient limits of fixed degree. The proof uses powers of `X + 1` and Schur composition.

Source: Ming-Jian Ding and Jiang Zeng, *Some New Results on the Minuscule Polynomials of Type A*,
Journal of Integer Sequences 28 (2025), Article 25.1.2, Lemma 18 (Pólya and Schur)
(arXiv:2308.16782v3).
-/

namespace MetaMathlibExt

open Polynomial Filter Topology

private theorem roots_nonpos_of_coeff_nonneg (p : ℝ[X]) (hp : ∀ k, 0 ≤ p.coeff k) :
    ∀ x ∈ p.roots, x ≤ 0 := by
  classical
  intro x hx
  by_contra h
  have hxpos : 0 < x := lt_of_not_ge h
  have hsum : (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * x ^ k) = 0 := by
    rw [← eval_eq_sum_range]
    exact (mem_roots (ne_zero_of_mem_roots hx)).mp hx
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k (_ : k ∈ Finset.range (p.natDegree + 1)) =>
      mul_nonneg (hp k) (pow_nonneg hxpos.le k))).mp hsum
  apply ne_zero_of_mem_roots hx
  ext k
  by_cases hk : k < p.natDegree + 1
  · exact (mul_eq_zero.mp (hterms k (Finset.mem_range.mpr hk))).resolve_right
      (pow_ne_zero k hxpos.ne')
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem binomial_coeff_nonneg (t : ℕ → ℝ) (ht : ∀ k, 0 ≤ t k) (n : ℕ) :
    ∀ k, 0 ≤ (∑ j ∈ Finset.range (n + 1), C ((n.choose j : ℝ) * t j) * X ^ j).coeff k := by
  classical
  intro k
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq]
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (ht k)
  · exact le_rfl

private theorem eval_norm_lower_bound (p : ℝ[X]) (hp : p.Splits) (z : ℂ) :
    ‖p.leadingCoeff‖ * |z.im| ^ p.natDegree ≤ ‖(p.map Complex.ofRealHom).eval z‖ := by
  rw [(hp.map Complex.ofRealHom).eval_eq_prod_roots, norm_mul,
    leadingCoeff_map, hp.roots_map, Multiset.map_map]
  simp only [Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, Function.comp_def]
  have hprod : |z.im| ^ p.roots.card ≤
      ‖(p.roots.map (fun r : ℝ => z - (r : ℂ))).prod‖ := by
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons r rs ih =>
      rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
      have hnorm : |z.im| ≤ ‖z - (r : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm (z - (r : ℂ))
      exact mul_le_mul hnorm ih (pow_nonneg (abs_nonneg _) _) (norm_nonneg _)
  rw [hp.natDegree_eq_card_roots]
  exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)

private theorem splits_of_coeff_tendsto (p : ℝ[X]) (q : ℕ → ℝ[X])
    (hq : ∀ n, (q n).Splits) (hd : ∀ n, (q n).natDegree = p.natDegree)
    (hc : ∀ k, Tendsto (fun n => (q n).coeff k) atTop (𝓝 (p.coeff k))) : p.Splits := by
  classical
  by_cases hp : p = 0
  · rw [hp]
    exact Splits.zero
  apply Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
  intro z hz
  have heval : Tendsto (fun n => (q n).map Complex.ofRealHom |>.eval z) atTop
      (𝓝 ((p.map Complex.ofRealHom).eval z)) := by
    have h := tendsto_finsetSum (Finset.range (p.natDegree + 1))
      (fun k (_ : k ∈ Finset.range (p.natDegree + 1)) =>
        (hc k).ofReal.mul_const (z ^ k))
    simpa only [eval_eq_sum_range, natDegree_map, hd, coeff_map, Complex.ofRealHom_eq_coe] using h
  have hzero : (p.map Complex.ofRealHom).eval z = 0 :=
    (mem_roots (ne_zero_of_mem_roots hz)).mp hz
  have hlead : Tendsto (fun n => ‖(q n).leadingCoeff‖ * |z.im| ^ p.natDegree) atTop
      (𝓝 (‖p.leadingCoeff‖ * |z.im| ^ p.natDegree)) := by
    simpa only [leadingCoeff, hd] using (hc p.natDegree).norm.mul_const (|z.im| ^ p.natDegree)
  have hle : ‖p.leadingCoeff‖ * |z.im| ^ p.natDegree ≤ 0 := by
    apply le_of_tendsto_of_tendsto' hlead
      (by simpa only [hzero, norm_zero] using heval.norm)
    intro n
    simpa only [hd] using eval_norm_lower_bound (q n) (hq n) z
  have him : z.im = 0 := by
    by_contra him
    have hpos := mul_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp))
      (pow_pos (abs_pos.mpr him) p.natDegree)
    exact (not_le_of_gt hpos) hle
  exact ⟨z.re, Complex.ext (by simp) (by simp [him])⟩

private noncomputable def weightedPolynomial (p : ℝ[X]) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k * a k) * X ^ k

private theorem weightedPolynomial_coeff (p : ℝ[X]) (a : ℕ → ℝ) (k : ℕ) :
    (weightedPolynomial p a).coeff k = p.coeff k * a k := by
  classical
  simp only [weightedPolynomial, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

private theorem schur_approximation_splits (t : ℕ → ℝ) (ht : ∀ k, 0 ≤ t k)
    (h : ∀ n, 1 ≤ n →
      (∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℝ) * t k) * X ^ k).Splits)
    (p : ℝ[X]) (hp : p.Splits) (n : ℕ) (hn : 1 ≤ n) :
    (weightedPolynomial p
      (fun k => t k * ((k.factorial : ℝ) * (n.choose k : ℝ) * (n : ℝ)⁻¹ ^ k))).Splits := by
  classical
  let j : ℝ[X] := ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℝ) * t k) * X ^ k
  let g := j.comp (C (n : ℝ)⁻¹ * X)
  have hjcoeff : ∀ k, j.coeff k = (n.choose k : ℝ) * t k := by
    intro k
    simp only [j, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  have hgcoeff : ∀ k, g.coeff k = (n.choose k : ℝ) * t k * (n : ℝ)⁻¹ ^ k := by
    intro k
    dsimp only [g]
    rw [comp_C_mul_X_coeff, hjcoeff]
  have hg : g.Splits := (h n hn).comp_of_natDegree_le_one
    ((natDegree_C_mul_le _ _).trans natDegree_X_le)
  have hsign : ∀ x ∈ g.roots, x ≤ 0 := by
    apply roots_nonpos_of_coeff_nonneg
    intro k
    rw [hgcoeff]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ht k))
      (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
  have hs := schur_factorial_hadamard_real_roots hp hg (Or.inl hsign)
  have heq : weightedPolynomial p
      (fun k => t k * ((k.factorial : ℝ) * (n.choose k : ℝ) * (n : ℝ)⁻¹ ^ k)) =
      ∑ k ∈ Finset.range (min p.natDegree g.natDegree + 1),
        C ((k.factorial : ℝ) * p.coeff k * g.coeff k) * X ^ k := by
    unfold weightedPolynomial
    trans ∑ k ∈ Finset.range (p.natDegree + 1),
      C ((k.factorial : ℝ) * p.coeff k * g.coeff k) * X ^ k
    · apply Finset.sum_congr rfl
      intro k _
      rw [hgcoeff]
      congr 2
      ring
    · symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hk hk'
      have hkg : g.natDegree < k := by
        simp only [Finset.mem_range] at hk hk'
        omega
      rw [coeff_eq_zero_of_natDegree_lt hkg, mul_zero, C_0, zero_mul]
  rw [heq]
  exact hs

@[expose] public section

/-- **Pólya–Schur characterization of multiplier sequences.** Let $t_0, t_1, \dots$ be
non-negative real numbers. Say a real polynomial splits over $\mathbb{R}$ if it is a constant
times a product of linear factors $x - r$ with $r$ real (the zero polynomial splits). Then the
following are equivalent: for every real polynomial $\sum_k a_k x^k$ that splits over
$\mathbb{R}$, the polynomial $\sum_k a_k t_k x^k$ splits over $\mathbb{R}$; and for every
$n \ge 1$, the polynomial $\sum_{k=0}^n \binom{n}{k} t_k x^k$ splits over $\mathbb{R}$ and its
roots are either all $\ge 0$ or all $\le 0$.

Source: Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, Journal of
Integer Sequences 28 (2025), Article 25.1.2, Lemma 18 (Pólya and Schur). -/
public theorem multiplier_sequence_iff (t : ℕ → ℝ) (ht : ∀ k, 0 ≤ t k) :
    (∀ p : ℝ[X], p.Splits →
      (∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k * t k) * X ^ k).Splits) ↔
    ∀ n, 1 ≤ n →
      (∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℝ) * t k) * X ^ k).Splits ∧
        ((∀ x ∈ (∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℝ) * t k) * X ^ k).roots,
            0 ≤ x) ∨
          ∀ x ∈ (∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℝ) * t k) * X ^ k).roots, x ≤ 0)
    := by
  constructor
  · intro h n _
    have hs := h ((X + 1) ^ n) (by simpa only [← C_1] using (Splits.X_add_C 1).pow n)
    have hd : ((X + 1 : ℝ[X]) ^ n).natDegree = n := by
      simpa only [C_1] using (natDegree_pow_X_add_C n (1 : ℝ))
    rw [hd] at hs
    simp only [coeff_X_add_one_pow] at hs
    exact ⟨hs, Or.inr (roots_nonpos_of_coeff_nonneg _ (binomial_coeff_nonneg t ht n))⟩
  · intro h p hp
    classical
    change (weightedPolynomial p t).Splits
    by_cases hzero : weightedPolynomial p t = 0
    · rw [hzero]
      exact Splits.zero
    let q (n : ℕ) := weightedPolynomial p (fun k => t k *
      ((k.factorial : ℝ) * ((n + (p.natDegree + 1)).choose k : ℝ) *
        ((n + (p.natDegree + 1) : ℕ) : ℝ)⁻¹ ^ k))
    have hdegree : (weightedPolynomial p t).natDegree ≤ p.natDegree := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [weightedPolynomial_coeff, coeff_eq_zero_of_natDegree_lt hk, zero_mul]
    apply splits_of_coeff_tendsto (weightedPolynomial p t) q
    · intro n
      exact schur_approximation_splits t ht (fun n hn => (h n hn).1) p hp _ (by omega)
    · intro n
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · apply natDegree_le_iff_coeff_eq_zero.mpr
        intro k hk
        dsimp only [q]
        rw [weightedPolynomial_coeff, ← mul_assoc, ← weightedPolynomial_coeff p t k,
          coeff_eq_zero_of_natDegree_lt hk, zero_mul]
      · dsimp only [q]
        rw [weightedPolynomial_coeff, ← mul_assoc]
        apply mul_ne_zero
        · exact (weightedPolynomial_coeff p t _).symm ▸ leadingCoeff_ne_zero.mpr hzero
        · apply mul_ne_zero
          · apply mul_ne_zero
            · exact_mod_cast (Nat.factorial_pos _).ne'
            · exact_mod_cast (Nat.choose_pos (by omega)).ne'
          · apply pow_ne_zero
            apply inv_ne_zero
            exact_mod_cast (by omega : n + (p.natDegree + 1) ≠ 0)
    · intro k
      have hr : Tendsto (fun n : ℕ => (n : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop 1] with n hn
        symm
        exact mul_inv_cancel₀ (by exact_mod_cast (by omega : n ≠ 0))
      have hl := ProbabilityTheory.tendsto_choose_mul_pow_atTop k hr
      have hlim : Tendsto
          (fun n : ℕ => (k.factorial : ℝ) * (n.choose k : ℝ) * (n : ℝ)⁻¹ ^ k)
          atTop (𝓝 1) := by
        have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        simpa only [one_pow, mul_div_cancel₀ _ hfac, mul_assoc] using
          hl.const_mul (k.factorial : ℝ)
      have hh := (hlim.comp (tendsto_add_atTop_nat (p.natDegree + 1))).const_mul
        (p.coeff k * t k)
      simpa only [q, weightedPolynomial_coeff, mul_one, mul_assoc,
        Function.comp_apply] using hh

end

end MetaMathlibExt
