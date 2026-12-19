/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.GaussLucas
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Lalín–Smyth's characterization of polynomials with unimodular zeros -/

public noncomputable section
namespace Polynomial
namespace LalinSmyth
open ComplexConjugate
private abbrev P := ℂ[X]
private abbrev rev (h : P) := h.reverse.map (starRingEnd ℂ)
private abbrev factors (s : Multiset ℂ) : P := (s.map (fun a ↦ X - C a)).prod

private lemma rev_mul (f g : P) : rev (f * g) = rev f * rev g := by
  rw [rev, reverse_mul_of_domain, Polynomial.map_mul]

private lemma rev_linear (a : ℂ) : rev (X - C a) = 1 - C (conj a) * X := by
  change (reflect (X - C a).natDegree (X - C a)).map _ = _
  rw [natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C, Polynomial.map_sub]
  simp

-- A product of unit-circle linear factors is its conjugate reversal up to phase.
private lemma phase {p : P} (pn : p ≠ 0) (roots : ∀ w ∈ p.roots, ‖w‖ = 1) :
    ∃ ε : ℂ, ‖ε‖ = 1 ∧ p = C ε * rev p := by
  have step (s : Multiset ℂ) (hs : ∀ w ∈ s, ‖w‖ = 1) :
      ∃ ε : ℂ, ‖ε‖ = 1 ∧ factors s = C ε * rev (factors s) := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨1, norm_one, by simp [factors, rev, reverse]⟩
    | cons a s ih =>
      obtain ⟨δ, hd, e⟩ := ih (fun w hw ↦ hs w (Multiset.mem_cons_of_mem hw))
      have ac : a * conj a = 1 := by
        rw [Complex.mul_conj', hs a (Multiset.mem_cons_self ..)]; norm_num
      have one : (X - C a : P) = C (-a) * rev (X - C a) := by
        have e : (C a : P) * C (conj a) = 1 := by rw [← map_mul, ac, map_one]
        rw [rev_linear, map_neg]; linear_combination -X * (sub_eq_zero.mpr e)
      refine ⟨-a * δ, by simp [hs a (Multiset.mem_cons_self ..), hd], ?_⟩
      simp only [factors, Multiset.map_cons, Multiset.prod_cons]
      change (X - C a) * factors s = C _ * rev ((X - C a) * factors s)
      rw [rev_mul, map_mul]; calc
        _ = (C (-a) * rev (X - C a)) * (C δ * rev (factors s)) := congrArg₂ (· * ·) one e
        _ = _ := by ring
  obtain ⟨δ, hd, e⟩ := step p.roots roots
  let c := p.leadingCoeff
  have cn : c ≠ 0 := leadingCoeff_ne_zero.mpr pn
  have cc : conj c ≠ 0 := by simpa using cn
  have fac : p = C c * factors p.roots := (IsAlgClosed.splits p).eq_prod_roots
  refine ⟨(c / conj c) * δ, by simp [hd, cn], ?_⟩
  conv_rhs => rw [fac, rev_mul]
  have rc : rev (C c) = C (conj c) := by simp [rev]
  rw [rc, map_mul]; calc
    p = C c * (C δ * rev (factors p.roots)) := fac.trans (congrArg (C c * ·) e)
    _ = _ := by
      have eq : C (c / conj c) * C (conj c) = (C c : P) := by rw [← map_mul, div_mul_cancel₀ _ cc]
      rw [← eq]; ring

private lemma construct {p : P} {k : ℕ} (deg : p.natDegree = k + 1)
    (roots : ∀ w ∈ p.roots, ‖w‖ = 1) :
    ∃ (h : P) (ε : ℂ), h ≠ 0 ∧ h.natDegree < p.natDegree ∧ (∀ w ∈ h.roots, ‖w‖ ≤ 1) ∧
      ‖ε‖ = 1 ∧ p = X ^ (p.natDegree - h.natDegree) * h + C ε * rev h := by
  let N : ℂ := (k + 1 : ℕ)
  have nn : N ≠ 0 := by dsimp [N]; exact_mod_cast Nat.succ_ne_zero k
  let h := C N⁻¹ * p.derivative
  have pos : 0 < p.natDegree := by omega
  have pn := ne_zero_of_natDegree_gt pos
  obtain ⟨ε, unit, ep⟩ := phase pn roots
  have coeff_sym (j : ℕ) (hj : j ≤ k + 1) : p.coeff j = ε * conj (p.coeff (k + 1 - j)) := by
    have e := congrArg (fun f : P ↦ f.coeff j) ep
    simpa only [coeff_C_mul, coeff_map, coeff_reverse, deg, revAt_le hj] using e
  have dh : h.natDegree = k := by
    simp [h, natDegree_C_mul (inv_ne_zero nn), natDegree_derivative, deg]
  refine ⟨h, ε, mul_ne_zero (C_ne_zero.mpr (inv_ne_zero nn)) (derivative_ne_zero.mpr pos.ne'),
    by omega, ?_, unit, ?_⟩
  · intro w hw
    rw [show h.roots = p.derivative.roots from roots_C_mul _ (inv_ne_zero nn)] at hw
    have inside : p.rootSet ℂ ⊆ Metric.closedBall 0 1 := by
      intro z hz; rw [mem_rootSet, coe_aeval_eq_eval] at hz
      simpa using (roots z ((mem_roots pn).mpr hz.2)).le
    have derivMem : w ∈ p.derivative.rootSet ℂ := by
      rw [mem_rootSet, coe_aeval_eq_eval]; exact mem_roots'.mp hw
    have mem := convexHull_min inside (convex_closedBall (0 : ℂ) 1)
      (rootSet_derivative_subset_convexHull_rootSet (natDegree_pos_iff_degree_pos.mp pos) derivMem)
    simpa using mem
  · rw [deg, dh, Nat.add_sub_cancel_left, pow_one]
    have hc (i : ℕ) : h.coeff i = N⁻¹ * (p.coeff (i + 1) * (i + 1 : ℂ)) := by
      rw [show h = _ from rfl, coeff_C_mul, coeff_derivative]
    have xcoeff (i : ℕ) : (X * h).coeff i = N⁻¹ * (i : ℂ) * p.coeff i := by
      cases i with
      | zero => simp
      | succ i => rw [coeff_X_mul, hc]; push_cast; ring
    ext i; rw [coeff_add, coeff_C_mul, xcoeff]; change _ = _ + ε * (rev h).coeff i
    by_cases lo : i ≤ k
    · rw [coeff_map, coeff_reverse, dh, revAt_le lo, hc]
      have ind : k - i + 1 = k + 1 - i := by omega
      rw [ind, map_mul, map_mul, map_inv₀]
      have cN : conj N = N := by simp [N]
      rw [cN]; simp only [map_add, map_natCast, map_one]
      have rel := coeff_sym i (by omega)
      have kk : ((k - i : ℕ) : ℂ) + 1 = N - i := by dsimp [N]; push_cast [Nat.cast_sub lo]; ring
      rw [kk, rel]; field_simp; ring
    · have zero : (rev h).coeff i = 0 := coeff_eq_zero_of_natDegree_lt
        ((natDegree_map_le.trans h.reverse_natDegree_le).trans_lt (by omega))
      rw [zero, mul_zero, add_zero]
      rcases eq_or_lt_of_le (show k + 1 ≤ i by omega) with rfl | hi
      · change _ = N⁻¹ * N * _; rw [inv_mul_cancel₀ nn, one_mul]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i), mul_zero]

-- Factorwise disk comparison, including equality for boundary roots.
private lemma factor_diff (a z : ℂ) :
    ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]; ring

private lemma compare {h : P} (hn : h ≠ 0) (disk : ∀ w ∈ h.roots, ‖w‖ ≤ 1) (z : ℂ) :
    (‖z‖ < 1 → ‖h.eval z‖ ≤ ‖(rev h).eval z‖ ∧ (rev h).eval z ≠ 0) ∧
    (1 < ‖z‖ → ‖(rev h).eval z‖ ≤ ‖h.eval z‖ ∧ h.eval z ≠ 0) := by
  let cmp (f : P) := (‖z‖ < 1 → ‖f.eval z‖ ≤ ‖(rev f).eval z‖ ∧ (rev f).eval z ≠ 0) ∧
    (1 < ‖z‖ → ‖(rev f).eval z‖ ≤ ‖f.eval z‖ ∧ f.eval z ≠ 0)
  have mul {f g} (hf : cmp f) (hg : cmp g) : cmp (f * g) := by
    dsimp only [cmp] at hf hg ⊢; rw [rev_mul, eval_mul, eval_mul, norm_mul, norm_mul]
    exact ⟨fun e ↦ ⟨mul_le_mul (hf.1 e).1 (hg.1 e).1 (norm_nonneg _) (norm_nonneg _),
      mul_ne_zero (hf.1 e).2 (hg.1 e).2⟩, fun e ↦ ⟨mul_le_mul (hf.2 e).1 (hg.2 e).1
      (norm_nonneg _) (norm_nonneg _), mul_ne_zero (hf.2 e).2 (hg.2 e).2⟩⟩
  have atom (a : ℂ) (ha : ‖a‖ ≤ 1) : cmp (X - C a) := by
    dsimp only [cmp]; rw [rev_linear]; simp only [eval_sub, eval_X, eval_C, eval_one, eval_mul]
    have an : 0 ≤ 1 - ‖a‖ ^ 2 := by
      nlinarith [(sq_le_sq₀ (norm_nonneg a) zero_le_one).mpr ha]
    constructor
    · intro zi; constructor
      · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        have zn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [(sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr zi]
        linarith [factor_diff a z, mul_nonneg zn an]
      · apply sub_ne_zero.mpr; intro eq
        have e := congrArg norm eq; rw [norm_one, norm_mul, Complex.norm_conj] at e
        linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg z)]
    · intro zo; constructor
      · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        have zn : 1 - ‖z‖ ^ 2 ≤ 0 := by nlinarith [(sq_lt_sq₀ zero_le_one (norm_nonneg _)).mpr zo]
        linarith [factor_diff a z, mul_nonpos_of_nonpos_of_nonneg zn an]
      · exact sub_ne_zero.mpr fun eq ↦ (not_le_of_gt zo) (eq ▸ ha)
  have cons (c : ℂ) (nc : c ≠ 0) : cmp (C c) := by simp [cmp, rev, nc]
  have step (s : Multiset ℂ) (hs : ∀ w ∈ s, ‖w‖ ≤ 1) : cmp (factors s) := by
    induction s using Multiset.induction_on with
    | empty => simpa [factors] using cons 1 one_ne_zero
    | cons a s ih =>
      simp only [factors, Multiset.map_cons, Multiset.prod_cons]
      change cmp ((X - C a) * factors s)
      exact mul (atom a (hs _ (Multiset.mem_cons_self ..)))
        (ih fun w hw ↦ hs _ (Multiset.mem_cons_of_mem hw))
  have eq : h = C h.leadingCoeff * factors h.roots := (IsAlgClosed.splits h).eq_prod_roots
  change cmp h
  exact (congrArg cmp eq).mpr (mul (cons _ (leadingCoeff_ne_zero.mpr hn)) (step h.roots disk))

end LalinSmyth

open LalinSmyth in
/-- **Lalín–Smyth's characterization of polynomials with unimodular zeros.** A complex polynomial
$p$ of positive degree $d$ has all its zeros on the unit circle if and only if it can be written
$p=X^{d-m}h+\lambda h^*$, where $h\ne0$ has degree $m<d$, all its roots lie in the closed unit
disk, $|\lambda|=1$, and $h^*$ conjugates the coefficients of the degree-$m$ reversal of $h$.

Source: M. N. Lalín and C. J. Smyth, *Unimodularity of zeros of self-inversive polynomials*,
Acta Math. Hungar. 138 (2013), no. 1–2, 85–101, [DOI](https://doi.org/10.1007/s10474-012-0225-4),
read in [arXiv:1201.0774v1](https://arxiv.org/pdf/1201.0774v1), §2, Theorem 1 and (5)–(6),
p. 3. The observation that unit-circle zeros imply self-inversiveness is stated in §1, p. 1. -/
theorem lalin_smyth_unimodularity (p : ℂ[X]) (hp : 0 < p.natDegree) :
    (∀ z ∈ p.roots, ‖z‖ = 1) ↔ ∃ (h : ℂ[X]) (ε : ℂ), h ≠ 0 ∧ h.natDegree < p.natDegree ∧
      (∀ z ∈ h.roots, ‖z‖ ≤ 1) ∧ ‖ε‖ = 1 ∧
      p = X ^ (p.natDegree - h.natDegree) * h + C ε * h.reverse.map (starRingEnd ℂ) := by
  classical
  constructor
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'; exact construct hk
  · rintro ⟨h, ε, hn, lt, disk, unit, eq⟩ z hz
    have zero := (isRoot_of_mem_roots hz).eq_zero
    rw [eq, eval_add, eval_mul, eval_mul, eval_pow, eval_X, eval_C] at zero
    have same := congrArg norm (eq_neg_of_add_eq_zero_left zero)
    rw [norm_mul, norm_pow, norm_neg, norm_mul, unit, one_mul] at same
    obtain ⟨inside, outside⟩ := compare hn disk z
    rcases lt_trichotomy ‖z‖ 1 with zi | zi | zo
    · have pow := pow_lt_one₀ (norm_nonneg _) zi (show p.natDegree - h.natDegree ≠ 0 by omega)
      rcases inside zi with ⟨le, nonzero⟩
      nlinarith [mul_lt_mul_of_pos_right pow (norm_pos_iff.mpr nonzero),
        mul_le_mul_of_nonneg_left le (pow_nonneg (norm_nonneg z) (p.natDegree - h.natDegree))]
    · exact zi
    · have pow := one_lt_pow₀ zo (show p.natDegree - h.natDegree ≠ 0 by omega)
      rcases outside zo with ⟨le, nonzero⟩
      nlinarith [mul_lt_mul_of_pos_right pow (norm_pos_iff.mpr nonzero)]

end Polynomial
