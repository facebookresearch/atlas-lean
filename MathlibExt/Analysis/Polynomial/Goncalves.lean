/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gonçalves' coefficient-energy bound for Mahler measure -/

public noncomputable section
namespace Polynomial
open ComplexConjugate Finset
namespace Goncalves

-- A reflected factorization retains the boundary modulus and the product of endpoint moduli.
private def Reflected (p : ℂ[X]) : Prop := p ≠ 0 ∧ ∃ q : ℂ[X], q ≠ 0 ∧
    q.natDegree = p.natDegree ∧ ‖q.leadingCoeff‖ = p.mahlerMeasure ∧
    ‖q.coeff 0‖ * ‖q.leadingCoeff‖ = ‖p.coeff 0‖ * ‖p.leadingCoeff‖ ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ = ‖p.eval z‖

private lemma refl_const (c : ℂ) (hc : c ≠ 0) : Reflected (C c) := by
  exact ⟨C_ne_zero.mpr hc, C c, C_ne_zero.mpr hc, rfl, by simp, rfl, fun _ _ ↦ rfl⟩

private lemma refl_mul {p f : ℂ[X]} (hp : Reflected p) (hf : Reflected f) : Reflected (p * f) := by
  obtain ⟨pn, q, qn, dq, lq, eq, bq⟩ := hp
  obtain ⟨fn, g, gn, dg, lg, eg, bg⟩ := hf
  refine ⟨mul_ne_zero pn fn, q * g, mul_ne_zero qn gn, ?_, ?_, ?_, ?_⟩
  · rw [natDegree_mul qn gn, natDegree_mul pn fn, dq, dg]
  · rw [leadingCoeff_mul, norm_mul, lq, lg, mahlerMeasure_mul]
  · simp only [mul_coeff_zero, leadingCoeff_mul, norm_mul]
    rw [mul_mul_mul_comm, eq, eg, mul_mul_mul_comm]
  · intro z hz; simp only [eval_mul, norm_mul, bq z hz, bg z hz]

private lemma refl_linear (r : ℂ) : Reflected (X - C r) := by
  have pn := X_sub_C_ne_zero r
  rcases le_or_gt ‖r‖ 1 with hi | ho
  · exact ⟨pn, X - C r, pn, rfl, by simp [max_eq_left hi], rfl, fun _ _ ↦ rfl⟩
  · have rn : r ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans ho)
    have cn : -conj r ≠ 0 := by simpa using rn
    let q := (C (-conj r) * X + C 1 : ℂ[X])
    have dq : q.degree = 1 := by
      dsimp only [q]
      rw [degree_add_eq_left_of_degree_lt (degree_C_lt_degree_C_mul_X cn), degree_C_mul_X cn]
    have lq : q.leadingCoeff = -conj r := by
      dsimp only [q]
      rw [leadingCoeff_add_of_degree_lt' (degree_C_lt_degree_C_mul_X cn), leadingCoeff_mul]
      simp
    refine ⟨pn, q, leadingCoeff_ne_zero.mp (lq ▸ cn), ?_, ?_, ?_, ?_⟩
    · simpa only [natDegree_X_sub_C] using (natDegree_eq_of_degree_eq_some (n := 1) dq)
    · simp [lq, max_eq_right ho.le]
    · rw [lq]; simp [q, mul_coeff_zero]
    · intro z hz
      have cz : conj z * z=1 := by rw [Complex.conj_mul', hz]; norm_num
      have e : q.eval z = conj (z - r) * z := by
        simp only [q, eval_add, eval_mul, eval_C, eval_X, map_sub, sub_mul, cz]; ring
      rw [e, norm_mul, Complex.norm_conj, hz, mul_one, eval_sub, eval_X, eval_C]

private lemma exists_reflected (p : ℂ[X]) (pn : p ≠ 0) : Reflected p := by
  have factors (s : Multiset ℂ) : Reflected ((s.map (fun r ↦ X - C r)).prod) := by
    induction s using Multiset.induction_on with
    | empty => simpa using refl_const 1 one_ne_zero
    | cons a s ih =>
      simpa only [Multiset.map_cons, Multiset.prod_cons] using refl_mul (refl_linear a) ih
  exact (congrArg Reflected (IsAlgClosed.splits p).eq_prod_roots).mpr
    (refl_mul (refl_const p.leadingCoeff (leadingCoeff_ne_zero.mpr pn)) (factors p.roots))

private lemma endpoints (p : ℂ[X]) (hd : 0 < p.natDegree) :
    ‖p.leadingCoeff‖ ^ 2 + ‖p.coeff 0‖ ^ 2 ≤ ∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 := by
  change _ ≤ p.sum (fun _ a ↦ ‖a‖ ^ 2)
  rw [sum_over_range _ (by simp), sum_range_succ, coeff_natDegree, add_comm]
  have sub : ‖p.coeff 0‖ ^ 2 ≤ ∑ k ∈ range p.natDegree, ‖p.coeff k‖ ^ 2 :=
    single_le_sum (fun k _ ↦ sq_nonneg ‖p.coeff k‖) (mem_range.mpr hd)
  linarith

end Goncalves

open Goncalves in
/-- **Gonçalves' inequality for complex polynomials.** Let $p=\sum_{k=0}^d a_k X^k$ have positive
degree, and let $M$ be its multiplicative Mahler measure. Then
$M^2+|a_0 a_d|^2/M^2\le\sum_{k=0}^d |a_k|^2$. The constant term may vanish.

Source: P. Borwein, M. J. Mossinghoff and J. D. Vaaler, *Generalizations of Gonçalves' inequality*,
Proc. Amer. Math. Soc. 135 (2007), no. 1, 253–261,
[DOI](https://doi.org/10.1090/S0002-9939-06-08454-1), read in
[arXiv:math/0501163v1](https://arxiv.org/pdf/math/0501163v1), §1, (1.2)–(1.5), p. 2.
The authors attribute (1.4) to J. V. Gonçalves [1] (not read). The displayed bound is the square
of [(1.5), p. 2](https://arxiv.org/pdf/math/0501163v1#page=2);
[(1.12), p. 3](https://arxiv.org/pdf/math/0501163v1#page=3) identifies the squared circle norm
with the sum of squared coefficient moduli. -/
theorem goncalves_mahlerMeasure (p : ℂ[X]) (hd : 0 < p.natDegree) :
    p.mahlerMeasure ^ 2 + ‖p.coeff 0 * p.leadingCoeff‖ ^ 2 / p.mahlerMeasure ^ 2 ≤
      ∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 := by
  have pn := ne_zero_of_natDegree_gt hd
  have pos := mahlerMeasure_pos_of_ne_zero pn
  by_cases zero : p.coeff 0 = 0
  · simp only [zero, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, add_zero]
    have h := (sq_le_sq₀ pos.le (Real.sqrt_nonneg _)).mpr p.mahlerMeasure_le_sqrt_sum_sq_norm_coeff
    rwa [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at h
  obtain ⟨_, q, _, deg, top, ends, boundary⟩ := exists_reflected p pn
  have energy : (∑ k ∈ q.support, ‖q.coeff k‖ ^ 2) = ∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 := by
    rw [sum_sq_norm_coeff_eq_circleAverage, sum_sq_norm_coeff_eq_circleAverage]
    apply Real.circleAverage_congr_sphere; intro z hz
    exact congrArg (· ^ 2) (boundary z (by simpa using hz))
  have ec : ‖p.coeff 0 * p.leadingCoeff‖ / p.mahlerMeasure = ‖q.coeff 0‖ := by
    apply (div_eq_iff pos.ne').mpr; rw [norm_mul, ← top, ends]
  rw [← div_pow, ec, ← top, ← energy]; exact endpoints q (deg ▸ hd)

/-- **Binomials attain Gonçalves' bound.** For $p=aX^d+b$ with $d\ge1$ and $a\ne0$,
$M(p)=\max(|a|,|b|)$, and the two terms of Gonçalves' bound sum to the coefficient energy.
This includes monomials and binomials whose roots lie on the unit circle.

Source: P. Borwein, M. J. Mossinghoff and J. D. Vaaler, *Generalizations of Gonçalves' inequality*,
Proc. Amer. Math. Soc. 135 (2007), no. 1, 253–261,
[DOI](https://doi.org/10.1090/S0002-9939-06-08454-1), read in
[arXiv:math/0501163v1](https://arxiv.org/pdf/math/0501163v1), §1, p. 2, for the equality
example $c(X^d-1)$ after (1.4); §2, Corollary 5, p. 6, for equality in the binomial norm bound
at exponent two. Here the binomial measure and equality in (1.5) are verified directly. -/
theorem goncalves_mahlerMeasure_binomial {d : ℕ} (hd : 0 < d) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    let p := C a * X ^ d + C b
    p.mahlerMeasure = max ‖a‖ ‖b‖ ∧
      p.mahlerMeasure ^ 2 + ‖p.coeff 0 * p.leadingCoeff‖ ^ 2 / p.mahlerMeasure ^ 2 =
        ∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 := by
  classical
  let p := C a * X ^ d + C b
  have dl : (C b).degree < (C a * X ^ d).degree := by
    rw [degree_C_mul_X_pow d ha]; exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hd)
  have deg : p.natDegree = d := by
    apply natDegree_eq_of_degree_eq_some; dsimp only [p]
    rw [degree_add_eq_left_of_degree_lt dl, degree_C_mul_X_pow d ha]
  have top : p.leadingCoeff = a := by
    dsimp only [p]; rw [leadingCoeff_add_of_degree_lt' dl, leadingCoeff_mul]; simp
  have bot : p.coeff 0 = b := by simp [p, coeff_X_pow, hd.ne]
  have ab : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have root (r : ℂ) (hr : r ∈ p.roots) : ‖r‖ ^ d = ‖b‖ / ‖a‖ := by
    have e := (isRoot_of_mem_roots hr).eq_zero
    simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X] at e
    apply (eq_div_iff ab.ne').mpr
    rw [mul_comm, ← norm_pow, ← norm_mul, eq_neg_of_add_eq_zero_left e, norm_neg]
  have mm : p.mahlerMeasure = max ‖a‖ ‖b‖ := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, top]
    rcases le_total ‖b‖ ‖a‖ with h | h
    · rw [max_eq_left h]
      have e : p.roots.map (fun r ↦ max 1 ‖r‖) = p.roots.map (fun _ ↦ (1 : ℝ)) := by
        apply Multiset.map_congr rfl; intro r hr; apply max_eq_left
        apply (pow_le_one_iff_of_nonneg (norm_nonneg _) hd.ne').mp; rw [root r hr]
        exact (div_le_one ab).mpr h
      rw [e]; simp
    · rw [max_eq_right h]
      have e : p.roots.map (fun r ↦ max 1 ‖r‖) = p.roots.map norm := by
        apply Multiset.map_congr rfl; intro r hr; apply max_eq_right
        apply (one_le_pow_iff_of_nonneg (norm_nonneg _) hd.ne').mp; rw [root r hr]
        exact (one_le_div ab).mpr h
      rw [e]
      have val := congrArg norm (IsAlgClosed.splits p).coeff_zero_eq_leadingCoeff_mul_prod_roots
      have ep : ‖p.roots.prod‖ = (p.roots.map norm).prod :=
        map_multiset_prod (normHom : ℂ →*₀ ℝ) p.roots
      simpa only [bot, top, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ep]
        using val.symm
  have en : (∑ k ∈ p.support, ‖p.coeff k‖ ^ 2) = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    change p.sum (fun _ v ↦ ‖v‖ ^ 2) = _; rw [sum_over_range _ (by simp), deg, sum_range_succ]
    have es : (∑ k ∈ range d, ‖p.coeff k‖ ^ 2) = ‖b‖ ^ 2 := by
      rw [sum_eq_single 0]; · rw [bot]
      · intro k hk kn; have kd := (mem_range.mp hk).ne
        simp [p, coeff_C_mul, coeff_X_pow, coeff_C, kd, kn]
      · simp [hd]
    rw [es, ← deg, coeff_natDegree, top, add_comm]
  change p.mahlerMeasure = _ ∧ _; refine ⟨mm, ?_⟩
  change p.mahlerMeasure ^ 2 + ‖p.coeff 0 * p.leadingCoeff‖ ^ 2 / p.mahlerMeasure ^ 2 = _
  rw [mm, bot, top, en, norm_mul]; rcases le_total ‖b‖ ‖a‖ with h | h
  · rw [max_eq_left h]; field_simp [ab.ne']
  · rw [max_eq_right h]; field_simp [(ab.trans_le h).ne']; ring

end Polynomial
