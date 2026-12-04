/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Polynomial.Bernstein

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.LinearAlgebra.Lagrange

/-!
# Integer Bernstein polynomials

The Kantorovich modification rounds each grid value multiplied by its binomial coefficient down
to an integer. We express the resulting polynomial in Mathlib's Bernstein basis and prove
necessary endpoint conditions for simultaneous uniform convergence on the unit interval.

The proof is copied from this repository's formalization of Borislav R. Draganov's paper
*Simultaneous approximation by Bernstein polynomials with integer coefficients*,
arXiv:1804.08248v2, Theorem 3.2. The original Lean development is
`FormalizedPapers/Analysis/Draganov2018/IntegerBernstein/SimultaneousApproximation.lean`.
The legacy producer is unverified.
-/

open Filter Set
open scoped Topology BigOperators Pointwise

namespace Polynomial

/-- The Kantorovich integer Bernstein polynomial sums
`⌊f (k / n) * n.choose k⌋ * X ^ k * (1 - X) ^ (n - k)` over `0 ≤ k ≤ n`,
with coefficients cast from `ℤ` to `ℝ`. At degree zero it is the constant `⌊f 0⌋`. -/
@[expose] public noncomputable def integerBernstein (n : ℕ) (f : ℝ → ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    C (⌊f ((k : ℝ) / n) * (n.choose k : ℝ)⌋ : ℝ) * X ^ k * (1 - X) ^ (n - k)

/-- The coefficient of the degree-`n` Bernstein basis term at `k` is the floored weighted grid
value divided by the binomial coefficient. The sum ranges over `0 ≤ k ≤ n`, where each such
binomial coefficient is positive. -/
public theorem integerBernstein_eq_sum_bernstein (n : ℕ) (f : ℝ → ℝ) :
    integerBernstein n f = ∑ k ∈ Finset.range (n + 1),
      C ((⌊f ((k : ℝ) / n) * (n.choose k : ℝ)⌋ : ℝ) / (n.choose k : ℝ)) *
        bernsteinPolynomial ℝ n k := by
  rw [integerBernstein]
  refine Finset.sum_congr rfl fun k hk => ?_
  let b : ℝ := n.choose k
  let a : ℝ := (⌊f ((k : ℝ) / n) * b⌋ : ℝ)
  have hb : b ≠ 0 := by
    change (n.choose k : ℝ) ≠ 0
    exact_mod_cast (Nat.choose_pos (Finset.mem_range_succ_iff.mp hk)).ne'
  have hcoeff : C (a / b) * C b = C a := by
    rw [← C_mul, div_mul_cancel₀ a hb]
  change C a * X ^ k * (1 - X) ^ (n - k) = C (a / b) * bernsteinPolynomial ℝ n k
  rw [bernsteinPolynomial, ← C_eq_natCast]
  change C a * X ^ k * (1 - X) ^ (n - k) =
    C (a / b) * (C b * X ^ k * (1 - X) ^ (n - k))
  rw [← hcoeff]
  simp only [mul_assoc]

namespace IntegerBernsteinProof

local notation "J" => Icc (0 : ℝ) 1

private lemma unique_interval : UniqueDiffOn ℝ J := uniqueDiffOn_Icc zero_lt_one

private lemma zero_mem_interval : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩

private lemma poly_smooth (p : Polynomial ℝ) (r : ℕ) : ContDiff ℝ r (fun x => p.eval x) := by
  have heval : (fun x : ℝ => p.aeval x) = fun x => p.eval x := by
    funext x
    exact congrFun (coe_aeval_eq_eval x) p
  rw [← heval]
  exact p.contDiff_aeval r

private lemma poly_deriv (p : Polynomial ℝ) (r : ℕ) :
    iteratedDeriv r (fun x => p.eval x) = fun x => (derivative^[r] p).eval x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    rw [Polynomial.deriv, Function.iterate_succ_apply']

private lemma poly_deriv_within (p : Polynomial ℝ) (r : ℕ) {x : ℝ} (hx : x ∈ J) :
    iteratedDerivWithin r (fun x => p.eval x) J x = (derivative^[r] p).eval x := by
  rw [iteratedDerivWithin_eq_iteratedDeriv unique_interval (poly_smooth p r).contDiffAt hx,
    poly_deriv]

private lemma poly_deriv_zero (p : Polynomial ℝ) (r : ℕ) :
    (derivative^[r] p).eval 0 = (r.factorial : ℝ) * p.coeff r := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

local notation "jet" f:max i:max => taylorCoeffWithin f i J 0

private lemma jet_eq_div (f : ℝ → ℝ) (i : ℕ) :
    jet f i = iteratedDerivWithin i f J 0 / (i.factorial : ℝ) := by
  simp only [taylorCoeffWithin, smul_eq_mul, div_eq_inv_mul]

private lemma jet_zero (f : ℝ → ℝ) : jet f 0 = f 0 := by simp [jet_eq_div]

private lemma jet_one (f : ℝ → ℝ) : jet f 1 = derivWithin f J 0 := by simp [jet_eq_div]

local notation "jetPoly" f:max r:max =>
  PolynomialModule.equivPolynomialSelf (taylorWithin f r J 0)

private lemma jetPoly_eq_sum (f : ℝ → ℝ) (r : ℕ) :
    jetPoly f r = ∑ i ∈ Finset.range (r + 1), C (jet f i) * X ^ i := by
  simp only [taylorWithin, map_sum, map_zero, sub_zero, PolynomialModule.comp_single, map_smul,
    PolynomialModule.equivPolynomialSelf_apply_eq, PolynomialModule.equivPolynomial_single,
    monomial_zero_left, smul_eq_mul, mul_comm]

private lemma jetPoly_eval (f : ℝ → ℝ) (r : ℕ) (x : ℝ) :
    (jetPoly f r).eval x = taylorWithinEval f r J 0 x := by
  simp only [jetPoly_eq_sum, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    taylor_within_apply, sub_zero, smul_eq_mul, jet_eq_div]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private lemma jetPoly_coeff (f : ℝ → ℝ) {r i : ℕ} (hi : i ≤ r) :
    (jetPoly f r).coeff i = jet f i := by
  simp only [jetPoly_eq_sum, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [hji.symm]
  · simp [Finset.mem_range, hi]

private lemma jetPoly_degree (f : ℝ → ℝ) (r : ℕ) : (jetPoly f r).degree < ((r + 1 : ℕ) : WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  simp only [jetPoly_eq_sum, finsetSum_coeff, coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro j hj
  have hji : i ≠ j := by have := Finset.mem_range.mp hj; omega
  simp [hji]

private lemma integer_coeff (f : ℝ → ℝ) (n i : ℕ) :
    ∃ z : ℤ, (integerBernstein n f).coeff i = z := by
  let p : Polynomial ℤ := ∑ k ∈ Finset.range (n + 1),
    C ⌊f ((k : ℝ) / n) * (n.choose k : ℝ)⌋ * X ^ k * (1 - X) ^ (n - k)
  refine ⟨p.coeff i, ?_⟩
  have hp : p.map (Int.castRingHom ℝ) = integerBernstein n f := by
    simp [p, integerBernstein, Polynomial.map_sum]
  rw [← hp, coeff_map]
  rfl

private lemma integer_limit_stabilizes {u : ℕ → ℝ} {a : ℝ}
    (hu : ∀ n, ∃ z : ℤ, u n = z) (h : Tendsto u atTop (𝓝 a)) :
    ∀ᶠ n in atTop, u n = a := by
  have ha : a ∈ Set.range (fun z : ℤ => (z : ℝ)) :=
    Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto h
      (Eventually.of_forall fun n => by obtain ⟨z, hz⟩ := hu n; exact ⟨z, hz.symm⟩)
  obtain ⟨z, rfl⟩ := ha
  filter_upwards [h.eventually (Metric.ball_mem_nhds (z : ℝ) zero_lt_one)] with n hn
  obtain ⟨w, hw⟩ := hu n
  rw [hw] at hn ⊢
  by_contra hne
  have hwz : w ≠ z := by intro he; exact hne (congrArg Int.cast he)
  exact (not_lt_of_ge (Int.pairwise_one_le_dist hwz)) hn

private lemma derivative_sub_poly {s i : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ s f J)
    (hi : i ≤ s) (p : Polynomial ℝ) {x : ℝ} (hx : x ∈ J) :
    iteratedDerivWithin i (fun x => p.eval x - f x) J x =
      (derivative^[i] p).eval x - iteratedDerivWithin i f J x := by
  have hfi : ContDiffOn ℝ i f J := hf.of_le (by exact_mod_cast hi)
  change iteratedDerivWithin i ((fun x => p.eval x) - f) J x = _
  rw [iteratedDerivWithin_sub hx unique_interval
    ((poly_smooth p i).contDiffOn x hx) (hfi x hx), poly_deriv_within p i hx]

private lemma jet_sub_poly {s i : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ s f J)
    (hi : i ≤ s) (p : Polynomial ℝ) :
    jet (fun x => p.eval x - f x) i = p.coeff i - jet f i := by
  rw [jet_eq_div, derivative_sub_poly hf hi p zero_mem_interval, poly_deriv_zero,
    sub_div, mul_div_cancel_left₀ _ (by exact_mod_cast i.factorial_ne_zero), jet_eq_div]

private lemma uniform_abs {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ}
    (h : TendstoUniformlyOn u v atTop J) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ J, |u n x - v x| < ε := by
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h) ε hε] with n hn x hx
  simpa only [Real.dist_eq, abs_sub_comm] using hn x hx

private lemma taylor_bound_unit {r : ℕ} {g : ℝ → ℝ} {ε : ℝ}
    (hg : ContDiffOn ℝ (r + 1 : ℕ) g J) (hε : 0 ≤ ε)
    (hbound : ∀ x ∈ J, |iteratedDerivWithin (r + 1) g J x| ≤ ε)
    {x : ℝ} (hx : x ∈ J) :
    |g x - (jetPoly g r).eval x| ≤ ε * x ^ (r + 1) := by
  have h := taylor_mean_remainder_bound hg hx (C := ε) (by
    simpa only [Real.norm_eq_abs] using hbound)
  rw [← jetPoly_eval, Real.norm_eq_abs, sub_zero] at h
  apply h.trans
  apply div_le_self (mul_nonneg hε (pow_nonneg hx.1 _))
  exact_mod_cast r.factorial_pos

private lemma taylor_error_tends_zero {r : ℕ} {f : ℝ → ℝ} {p : ℕ → Polynomial ℝ}
    (hf : ContDiffOn ℝ (r + 1 : ℕ) f J)
    (ht : TendstoUniformlyOn (fun n x => (derivative^[r + 1] (p n)).eval x)
      (iteratedDerivWithin (r + 1) f J) atTop J)
    {x : ℝ} (hx : x ∈ J) :
    Tendsto (fun n => (p n).eval x - f x -
      (jetPoly (fun t => (p n).eval t - f t) r).eval x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [uniform_abs ht (half_pos hε)] with n hn
  have h := taylor_bound_unit
    ((poly_smooth (p n) (r + 1)).contDiffOn.sub hf) (le_of_lt (half_pos hε))
    (fun t ht => by rw [derivative_sub_poly hf le_rfl (p n) ht]; exact (hn t ht).le) hx
  have hxpow : x ^ (r + 1) ≤ 1 := pow_le_one₀ hx.1 hx.2
  simp only [Real.dist_eq, sub_zero]
  exact (h.trans (mul_le_of_le_one_right (le_of_lt (half_pos hε)) hxpow)).trans_lt
    (half_lt_self hε)

private lemma coeff_convergence {s : ℕ} (hs : 0 < s) {f : ℝ → ℝ} {p : ℕ → Polynomial ℝ}
    (hf : ContDiffOn ℝ s f J)
    (h0 : TendstoUniformlyOn (fun n x => (p n).eval x) f atTop J)
    (ht : TendstoUniformlyOn (fun n x => (derivative^[s] (p n)).eval x)
      (iteratedDerivWithin s f J) atTop J)
    {i : ℕ} (hi : i ≤ s) :
    Tendsto (fun n => (p n).coeff i) atTop (𝓝 (jet f i)) := by
  rcases hi.eq_or_lt with hi | hi
  · subst i
    have h := (ht.tendsto_at zero_mem_interval).div_const (s.factorial : ℝ)
    simpa only [poly_deriv_zero, mul_div_cancel_left₀ _
      (show (s.factorial : ℝ) ≠ 0 by exact_mod_cast s.factorial_ne_zero), jet_eq_div] using h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  let nodes : ℕ → ℝ := fun j => (j : ℝ) / (r + 1 : ℕ)
  have hnodes : Set.InjOn nodes (Finset.range (r + 1)) := by
    intro a ha b hb hab
    apply Nat.cast_injective (R := ℝ)
    exact (div_left_inj₀ (by positivity : ((r + 1 : ℕ) : ℝ) ≠ 0)).mp hab
  have node_mem {j : ℕ} (hj : j ∈ Finset.range (r + 1)) : nodes j ∈ J := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · apply (div_le_one (by positivity : (0 : ℝ) < (r + 1 : ℕ))).mpr
      exact_mod_cast (Finset.mem_range.mp hj).le
  let q : ℕ → Polynomial ℝ := fun n => jetPoly (fun x => (p n).eval x - f x) r
  have hq : ∀ j ∈ Finset.range (r + 1),
      Tendsto (fun n => (q n).eval (nodes j)) atTop (𝓝 0) := by
    intro j hj
    have hval := (h0.tendsto_at (node_mem hj)).sub_const (f (nodes j))
    have hrem := taylor_error_tends_zero hf ht (node_mem hj)
    have h := hval.sub hrem
    simpa only [sub_self, sub_zero, sub_sub_cancel] using h
  have heq (n : ℕ) : (q n).coeff i = ∑ j ∈ Finset.range (r + 1),
      (q n).eval (nodes j) * (Lagrange.basis (Finset.range (r + 1)) nodes j).coeff i := by
    nth_rw 1 [Lagrange.eq_interpolate (f := q n) hnodes (by
      simpa only [Finset.card_range] using jetPoly_degree (fun x => (p n).eval x - f x) r)]
    simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul]
  have hc : Tendsto (fun n => (q n).coeff i) atTop (𝓝 0) := by
    simp_rw [heq]
    have h := tendsto_finsetSum (Finset.range (r + 1)) (fun j hj =>
      (hq j hj).mul_const ((Lagrange.basis (Finset.range (r + 1)) nodes j).coeff i))
    simpa only [zero_mul, Finset.sum_const_zero] using h
  have hir : i ≤ r := Nat.lt_succ_iff.mp hi
  have he (n : ℕ) : (q n).coeff i = (p n).coeff i - jet f i := by
    rw [jetPoly_coeff _ hir, jet_sub_poly hf hi.le]
  simp_rw [he] at hc
  exact tendsto_sub_nhds_zero_iff.mp hc

private lemma coeff_stabilizes {s : ℕ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ s f J)
    (h0 : TendstoUniformlyOn (fun n x => (integerBernstein n f).eval x) f atTop J)
    (ht : TendstoUniformlyOn (fun n x => (derivative^[s] (integerBernstein n f)).eval x)
      (iteratedDerivWithin s f J) atTop J) :
    ∀ᶠ n in atTop, ∀ i ≤ s, (integerBernstein n f).coeff i = jet f i := by
  have h (i : Fin (s + 1)) :
      ∀ᶠ n in atTop, (integerBernstein n f).coeff i = jet f i :=
    integer_limit_stabilizes (fun n => integer_coeff f n i)
      (coeff_convergence hs hf h0 ht (Nat.lt_succ_iff.mp i.isLt))
  filter_upwards [eventually_all.mpr h] with n hn i hi
  exact hn ⟨i, Nat.lt_succ_iff.mpr hi⟩

private lemma jet_poly_eq {r : ℕ} {g : ℝ → ℝ} (h : ∀ i ≤ r, jet g i = 0) :
    jetPoly g r = 0 := by
  rw [jetPoly_eq_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), C_0, zero_mul]

private lemma error_bound_from_zero_jet {s : ℕ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ s f J) (p : Polynomial ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hj : ∀ i < s, p.coeff i = jet f i)
    (hb : ∀ x ∈ J, |(derivative^[s] p).eval x - iteratedDerivWithin s f J x| ≤ ε)
    {x : ℝ} (hx : x ∈ J) : |p.eval x - f x| ≤ ε * x ^ s := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have h := taylor_bound_unit ((poly_smooth p (r + 1)).contDiffOn.sub hf) hε
    (fun t ht => by rw [derivative_sub_poly hf le_rfl p ht]; exact hb t ht) hx
  have hjp : jetPoly (fun t => p.eval t - f t) r = 0 := by
    apply jet_poly_eq
    intro i hi
    rw [jet_sub_poly hf (Nat.le_succ_of_le hi) p, hj i (Nat.lt_succ_iff.mpr hi), sub_self]
  simpa only [hjp, eval_zero, sub_zero] using h

private lemma all_derivatives_converge {s : ℕ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ s f J)
    (h0 : TendstoUniformlyOn (fun n x => (integerBernstein n f).eval x) f atTop J)
    (ht : TendstoUniformlyOn (fun n x => (derivative^[s] (integerBernstein n f)).eval x)
      (iteratedDerivWithin s f J) atTop J) :
    ∀ i ≤ s, TendstoUniformlyOn (fun n x => (derivative^[i] (integerBernstein n f)).eval x)
      (iteratedDerivWithin i f J) atTop J := by
  have hj := coeff_stabilizes hs hf h0 ht
  have hstep (i : ℕ) (hi : i < s)
      (hnext : TendstoUniformlyOn
        (fun n x => (derivative^[i + 1] (integerBernstein n f)).eval x)
        (iteratedDerivWithin (i + 1) f J) atTop J) :
      TendstoUniformlyOn (fun n x => (derivative^[i] (integerBernstein n f)).eval x)
        (iteratedDerivWithin i f J) atTop J := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [uniform_abs hnext (half_pos hε), hj] with n hn hjn x hx
    let g : ℝ → ℝ := fun t => (derivative^[i] (integerBernstein n f)).eval t -
      iteratedDerivWithin i f J t
    have hd (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt g
        ((derivative^[i + 1] (integerBernstein n f)).eval t -
          iteratedDerivWithin (i + 1) f J t) J t := by
      have hdiff := hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hi)
        unique_interval t ht
      convert ((derivative^[i] (integerBernstein n f)).hasDerivWithinAt t J).sub
        hdiff.hasDerivWithinAt using 1
      rw [Function.iterate_succ_apply', iteratedDerivWithin_succ]
    have hg0 : g 0 = 0 := by
      dsimp [g]
      rw [poly_deriv_zero, hjn i hi.le, jet_eq_div]
      field_simp
      ring
    have hbound := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd (fun t ht => by simpa only [Real.norm_eq_abs] using (hn t ht).le)
      zero_mem_interval hx
    rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hx.1] at hbound
    rw [Real.dist_eq, abs_sub_comm]
    exact (hbound.trans (mul_le_of_le_one_right (le_of_lt (half_pos hε)) hx.2)).trans_lt
      (half_lt_self hε)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact ht
  | of_succ i hi ih => exact hstep i hi ih

private noncomputable def raw (n : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1), C (a k) * X ^ k * (1 - X) ^ (n - k)

private lemma integerBernstein_raw (n : ℕ) (f : ℝ → ℝ) : integerBernstein n f =
    raw n (fun k => (⌊f ((k : ℝ) / n) * (n.choose k : ℝ)⌋ : ℝ)) := rfl

private lemma raw_sub (n : ℕ) (a b : ℕ → ℝ) :
    raw n (fun k => a k - b k) = raw n a - raw n b := by
  simp only [raw, C_sub, sub_mul, Finset.sum_sub_distrib]

private lemma raw_coeff (n k : ℕ) (a : ℕ → ℝ) (hk : k ≤ n) (ha : ∀ j < k, a j = 0) :
    (raw n a).coeff k = a k := by
  simp only [raw, finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    simp only [le_refl, ↓reduceIte, Nat.sub_self]
    rw [coeff_zero_eq_eval_zero]
    simp
  · intro j hj hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · simp [ha j h]
    · rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      simp [not_le_of_gt h]
  · simp [Finset.mem_range, hk]

private lemma raw_initial_zero {n r : ℕ} {a : ℕ → ℝ} (hr : r ≤ n)
    (h : ∀ k ≤ r, (raw n a).coeff k = 0) : ∀ k ≤ r, a k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rw [← raw_coeff n k a (hk.trans hr) (fun j hj => ih j hj (hj.le.trans hk))]
    exact h k hk

private lemma raw_affine {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    raw n (fun k => (a + b * ((k : ℝ) / n)) * (n.choose k : ℝ)) = C a + C b * X := by
  have hterm (k : ℕ) :
      C ((a + b * ((k : ℝ) / n)) * (n.choose k : ℝ)) * X ^ k * (1 - X) ^ (n - k) =
        C a * bernsteinPolynomial ℝ n k + C (b / n) * (k • bernsteinPolynomial ℝ n k) := by
    have hbk : b * ((k : ℝ) / n) = b / n * k := by ring
    rw [hbk]
    simp only [bernsteinPolynomial, nsmul_eq_mul, C_mul, C_add, map_natCast]
    ring
  simp only [raw, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [bernsteinPolynomial.sum, bernsteinPolynomial.sum_smul]
  simp only [mul_one, nsmul_eq_mul]
  have hcancel : C (b / (n : ℝ)) * (n : Polynomial ℝ) = C b := by
    rw [← map_natCast C n, ← C_mul, div_mul_cancel₀ b (by exact_mod_cast hn.ne')]
  rw [← mul_assoc, hcancel]

private lemma grid_choose {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (k : ℝ) / n * (n.choose k : ℝ) = ((n - 1).choose (k - 1) : ℝ) := by
  have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk] at h
  have he : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (n.choose k : ℝ) * (k : ℝ) := by
    exact_mod_cast h
  apply (mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0))
  calc
    (n : ℝ) * ((k : ℝ) / n * (n.choose k : ℝ)) = (n.choose k : ℝ) * (k : ℝ) := by
      field_simp
    _ = _ := he.symm

private lemma affine_grid_integer {n : ℕ} (hn : 0 < n) (a b : ℤ) (k : ℕ) :
    ∃ z : ℤ, ((a : ℝ) + (b : ℝ) * ((k : ℝ) / n)) * (n.choose k : ℝ) = z := by
  by_cases hk : k = 0
  · subst k
    exact ⟨a, by simp⟩
  · refine ⟨a * (n.choose k : ℤ) + b * ((n - 1).choose (k - 1) : ℤ), ?_⟩
    push_cast
    rw [add_mul, mul_assoc, grid_choose hn (Nat.pos_of_ne_zero hk)]

private lemma integerBernstein_sub_affine {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) (a b : ℤ) :
    integerBernstein n (fun x => f x - ((a : ℝ) + (b : ℝ) * x)) =
      integerBernstein n f - (C (a : ℝ) + C (b : ℝ) * X) := by
  rw [integerBernstein_raw, integerBernstein_raw, ← raw_affine hn (a : ℝ) (b : ℝ), ← raw_sub]
  congr 1
  ext k
  obtain ⟨z, hz⟩ := affine_grid_integer hn a b k
  rw [sub_mul, hz, Int.floor_sub_intCast]
  push_cast
  rfl

private lemma affine_deriv_within (a b : ℝ) (i : ℕ) {x : ℝ} (hx : x ∈ J) :
    iteratedDerivWithin i (fun x => a + b * x) J x =
      if i = 0 then a + b * x else if i = 1 then b else 0 := by
  rw [iteratedDerivWithin_fun_add hx unique_interval (by fun_prop) (by fun_prop),
    iteratedDerivWithin_const, iteratedDerivWithin_const_mul_field,
    iteratedDerivWithin_fun_id hx unique_interval]
  split_ifs <;> simp_all

private lemma sub_affine_deriv {s i : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ s f J)
    (hi : i ≤ s) (a b : ℝ) {x : ℝ} (hx : x ∈ J) :
    iteratedDerivWithin i (fun x => f x - (a + b * x)) J x =
      iteratedDerivWithin i f J x -
        (if i = 0 then a + b * x else if i = 1 then b else 0) := by
  change iteratedDerivWithin i (f - (fun x => a + b * x)) J x = _
  rw [iteratedDerivWithin_sub hx unique_interval
    ((hf.of_le (by exact_mod_cast hi)) x hx) (by fun_prop), affine_deriv_within a b i hx]

private lemma sub_affine_convergence {s : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ s f J) (a b : ℤ)
    (h0 : TendstoUniformlyOn (fun n x => (integerBernstein n f).eval x) f atTop J)
    (ht : TendstoUniformlyOn (fun n x => (derivative^[s] (integerBernstein n f)).eval x)
      (iteratedDerivWithin s f J) atTop J) :
    TendstoUniformlyOn
      (fun n x => (integerBernstein n (fun t => f t - ((a : ℝ) + (b : ℝ) * t))).eval x)
      (fun t => f t - ((a : ℝ) + (b : ℝ) * t)) atTop J ∧
    TendstoUniformlyOn
      (fun n x => (derivative^[s]
        (integerBernstein n (fun t => f t - ((a : ℝ) + (b : ℝ) * t)))).eval x)
      (iteratedDerivWithin s (fun t => f t - ((a : ℝ) + (b : ℝ) * t)) J) atTop J := by
  have hpoly : ∀ n ≥ 1,
      integerBernstein n (fun t => f t - ((a : ℝ) + (b : ℝ) * t)) =
        integerBernstein n f - (C (a : ℝ) + C (b : ℝ) * X) :=
    fun n hn => integerBernstein_sub_affine hn f a b
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [uniform_abs h0 hε, eventually_ge_atTop 1] with n hn hnp x hx
    rw [hpoly n hnp, eval_sub]
    simpa only [eval_add, eval_mul, eval_C, eval_X, Real.dist_eq, sub_sub_sub_cancel_right,
      abs_sub_comm] using hn x hx
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [uniform_abs ht hε, eventually_ge_atTop 1] with n hn hnp x hx
    rw [hpoly n hnp, iterate_derivative_sub, eval_sub, sub_affine_deriv hf le_rfl _ _ hx]
    have he : (derivative^[s] (C (a : ℝ) + C (b : ℝ) * X)).eval x =
        if s = 0 then (a : ℝ) + (b : ℝ) * x else if s = 1 then (b : ℝ) else 0 := by
      rw [← poly_deriv_within _ s hx]
      simpa only [eval_add, eval_C, eval_mul, eval_X] using affine_deriv_within (a : ℝ) (b : ℝ) s hx
    rw [he]
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right, abs_sub_comm] using hn x hx


private lemma grid_mem {k n : ℕ} (hn : 0 < n) (hk : k ≤ n) : (k : ℝ) / n ∈ J := by
  constructor
  · positivity
  · rw [div_le_one (by exact_mod_cast hn)]
    exact_mod_cast hk

private lemma grid_tends_within (k : ℕ) :
    Tendsto (fun n : ℕ => (k : ℝ) / n) atTop (𝓝[J] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_const_div_atTop_nhds_zero_nat (k : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  exact grid_mem (le_trans (le_max_right _ _) hn) (le_trans (le_max_left _ _) hn)

private lemma desc_ratio_limit (k : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
      have he : ∀ᶠ n : ℕ in atTop, ((n - k : ℕ) : ℝ) / (n : ℝ) = 1 - (k : ℝ) / n := by
        filter_upwards [eventually_ge_atTop (max k 1)] with n hn
        rw [Nat.cast_sub ((le_max_left _ _).trans hn), sub_div,
          div_self (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn)).ne')]
      have hh : Tendsto (fun n : ℕ => 1 - (k : ℝ) / n) atTop (𝓝 1) := by
        simpa only [sub_zero] using h
      exact hh.congr' (he.mono fun _ h => h.symm)
    convert (hsub.mul ih) using 1
    · ext n
      rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ']
      ring
    · simp

private lemma choose_ratio_limit (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ) / (n : ℝ) ^ k) atTop
      (𝓝 ((k.factorial : ℝ)⁻¹)) := by
  have h := (desc_ratio_limit k).div_const (k.factorial : ℝ)
  have he (n : ℕ) : (n.descFactorial k : ℝ) / (n : ℝ) ^ k / (k.factorial : ℝ) =
      (n.choose k : ℝ) / (n : ℝ) ^ k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    field_simp
  simpa only [he, one_div] using h

private lemma jetPoly_monomial {s : ℕ} {f : ℝ → ℝ} (h : ∀ i < s, jet f i = 0) :
    jetPoly f s = C (jet f s) * X ^ s := by
  rw [jetPoly_eq_sum, Finset.sum_range_succ]
  have he : ∑ i ∈ Finset.range s, C (jet f i) * X ^ i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [h i (Finset.mem_range.mp hi)]
  rw [he, zero_add]

private lemma taylor_ratio_limit {s : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ s f J)
    (hz : ∀ i < s, jet f i = 0) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => f ((k : ℝ) / n) / ((k : ℝ) / n) ^ s) atTop (𝓝 (jet f s)) := by
  have h := (Real.taylor_tendsto (convex_Icc (0 : ℝ) 1) zero_mem_interval hf).comp
    (grid_tends_within k)
  have he : ∀ᶠ n : ℕ in atTop,
      (f ((k : ℝ) / n) - taylorWithinEval f s J 0 ((k : ℝ) / n)) /
        ((k : ℝ) / n - 0) ^ s = f ((k : ℝ) / n) / ((k : ℝ) / n) ^ s - jet f s := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← jetPoly_eval, jetPoly_monomial hz, eval_mul, eval_C, eval_pow, eval_X, sub_zero,
      sub_div, mul_div_cancel_right₀ _ (pow_ne_zero _ (div_ne_zero
        (by exact_mod_cast hk.ne') (by exact_mod_cast (Nat.ne_of_gt hn))))]
  exact tendsto_sub_nhds_zero_iff.mp (h.congr' he)

private lemma weighted_grid_limit {s : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ s f J)
    (hz : ∀ i < s, jet f i = 0) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => f ((k : ℝ) / n) * (n.choose k : ℝ) *
      ((n : ℝ) ^ s / (n : ℝ) ^ k)) atTop
        (𝓝 (jet f s * (k : ℝ) ^ s / (k.factorial : ℝ))) := by
  have h := ((taylor_ratio_limit hf hz hk).mul_const ((k : ℝ) ^ s)).mul
    (choose_ratio_limit k)
  have he : ∀ᶠ n : ℕ in atTop,
      (f ((k : ℝ) / n) / ((k : ℝ) / n) ^ s * (k : ℝ) ^ s) *
        ((n.choose k : ℝ) / (n : ℝ) ^ k) =
      f ((k : ℝ) / n) * (n.choose k : ℝ) * ((n : ℝ) ^ s / (n : ℝ) ^ k) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [div_pow]
    field_simp
  simpa only [div_eq_mul_inv] using h.congr' he

private lemma diagonal_grid_limit {s : ℕ} (hs : 0 < s) {f : ℝ → ℝ} (hf : ContDiffOn ℝ s f J)
    (hz : ∀ i < s, jet f i = 0) :
    Tendsto (fun n : ℕ => f ((s : ℝ) / n) * (n.choose s : ℝ)) atTop
      (𝓝 (jet f s * (s : ℝ) ^ s / (s.factorial : ℝ))) := by
  apply (weighted_grid_limit hf hz hs).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [div_self (pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt hn))), mul_one]

private lemma floor_constraint {s : ℕ} (hs : 0 < s) {f : ℝ → ℝ} (hf : ContDiffOn ℝ s f J)
    (h0 : TendstoUniformlyOn (fun n x => (integerBernstein n f).eval x) f atTop J)
    (ht : TendstoUniformlyOn (fun n x => (derivative^[s] (integerBernstein n f)).eval x)
      (iteratedDerivWithin s f J) atTop J)
    (hz : ∀ i < s, jet f i = 0) :
    (∃ z : ℤ, jet f s = z) ∧
      jet f s ≤ jet f s * (s : ℝ) ^ s / (s.factorial : ℝ) ∧
      jet f s * (s : ℝ) ^ s / (s.factorial : ℝ) ≤ jet f s + 1 := by
  have hj := coeff_stabilizes hs hf h0 ht
  have ha : ∀ᶠ n : ℕ in atTop,
      (⌊f ((s : ℝ) / n) * (n.choose s : ℝ)⌋ : ℝ) = jet f s := by
    filter_upwards [hj, eventually_ge_atTop s] with n hn hsn
    have hlow : ∀ k < s, (⌊f ((k : ℝ) / n) * (n.choose k : ℝ)⌋ : ℝ) = 0 := by
      intro k hk
      apply raw_initial_zero (a := fun j => (⌊f ((j : ℝ) / n) * (n.choose j : ℝ)⌋ : ℝ))
        (hk.le.trans hsn) (fun j hj => ?_) k le_rfl
      change (integerBernstein n f).coeff j = 0
      rw [hn j (hj.trans hk.le), hz j (hj.trans_lt hk)]
    rw [← raw_coeff n s _ hsn hlow]
    exact hn s le_rfl
  have hl := diagonal_grid_limit hs hf hz
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := ha.exists
    exact ⟨⌊f ((s : ℝ) / n) * (n.choose s : ℝ)⌋, hn.symm⟩
  · apply ge_of_tendsto hl
    filter_upwards [ha] with n hn
    rw [← hn]
    exact Int.floor_le _
  · apply le_of_tendsto hl
    filter_upwards [ha] with n hn
    rw [← hn]
    exact (Int.lt_floor_add_one _).le

private lemma two_factorial_lt_pow {s : ℕ} (hs : 3 ≤ s) : 2 * s.factorial < s ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    rw [Nat.factorial_succ, Nat.pow_succ']
    calc
      2 * ((s + 1) * s.factorial) = (s + 1) * (2 * s.factorial) := by ring
      _ < (s + 1) * s ^ s := Nat.mul_lt_mul_of_pos_left ih (Nat.succ_pos _)
      _ ≤ (s + 1) * (s + 1) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)

private lemma high_jet_zero {s : ℕ} (hs : 3 ≤ s) {c : ℝ}
    (hc : ∃ z : ℤ, c = z)
    (hl : c ≤ c * (s : ℝ) ^ s / (s.factorial : ℝ))
    (hu : c * (s : ℝ) ^ s / (s.factorial : ℝ) ≤ c + 1) : c = 0 := by
  have hfac : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
  have hpow : 2 * (s.factorial : ℝ) < (s : ℝ) ^ s := by exact_mod_cast two_factorial_lt_pow hs
  rw [le_div_iff₀ hfac] at hl
  rw [div_le_iff₀ hfac] at hu
  obtain ⟨z, rfl⟩ := hc
  have hz : (0 : ℝ) ≤ z := by
    by_contra h
    have : (z : ℝ) < 0 := lt_of_not_ge h
    nlinarith
  have hzlt : (z : ℝ) < 1 := by
    by_contra h
    have hzge : (1 : ℝ) ≤ z := le_of_not_gt h
    have hmul := mul_pos (by nlinarith : 0 < (s : ℝ) ^ s - 2 * s.factorial)
      (lt_of_lt_of_le zero_lt_one hzge)
    nlinarith
  have hzz : z = 0 := by
    exact le_antisymm
      (by exact_mod_cast (Int.lt_add_one_iff.mp (by exact_mod_cast hzlt : z < 0 + 1)))
      (by exact_mod_cast hz)
  simp [hzz]

private lemma floor_scaled_limit {s k : ℕ} (hk : s < k) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ s f J) (hz : ∀ i < s, jet f i = 0) :
    Tendsto (fun n : ℕ => (⌊f ((k : ℝ) / n) * (n.choose k : ℝ)⌋ : ℝ) *
      ((n : ℝ) ^ s / (n : ℝ) ^ k)) atTop
      (𝓝 (jet f s * (k : ℝ) ^ s / (k.factorial : ℝ))) := by
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) ^ s / (n : ℝ) ^ k) atTop (𝓝 0) :=
    (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) hk).comp tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun n : ℕ =>
      (f ((k : ℝ) / n) * (n.choose k : ℝ) -
        (⌊f ((k : ℝ) / n) * (n.choose k : ℝ)⌋ : ℝ)) *
          ((n : ℝ) ^ s / (n : ℝ) ^ k)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => mul_nonneg (sub_nonneg.mpr (Int.floor_le _)) (by positivity))
      (fun n => ?_) hratio
    have h := Int.lt_floor_add_one (f ((k : ℝ) / n) * (n.choose k : ℝ))
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  have h := (weighted_grid_limit hf hz (lt_of_le_of_lt (Nat.zero_le s) hk)).sub hdiff
  convert h using 1
  · ext n
    ring
  · simp

private lemma binomial_layer_limit (k : ℕ) :
    Tendsto (fun n : ℕ => (1 - (n : ℝ)⁻¹) ^ (n - k)) atTop (𝓝 (Real.exp (-1))) := by
  have hpow : Tendsto (fun n : ℕ => (1 - (n : ℝ)⁻¹) ^ n) atTop (𝓝 (Real.exp (-1))) := by
    simpa only [neg_div, one_div, sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-1)
  have hfixed : Tendsto (fun n : ℕ => (1 - (n : ℝ)⁻¹) ^ k) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_nhds_zero_nat).pow k
  have h := hpow.div hfixed (by norm_num)
  have he : ∀ᶠ n : ℕ in atTop,
      (1 - (n : ℝ)⁻¹) ^ n / (1 - (n : ℝ)⁻¹) ^ k =
        (1 - (n : ℝ)⁻¹) ^ (n - k) := by
    filter_upwards [eventually_ge_atTop (max k 2)] with n hn
    have hk : k ≤ n := (le_max_left _ _).trans hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_right k 2).trans hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hbase : 1 - (n : ℝ)⁻¹ ≠ 0 := by
      intro hzero
      have he : (n : ℝ)⁻¹ = 1 := by linarith
      have hmul := inv_mul_cancel₀ hn0
      rw [he, one_mul] at hmul
      linarith
    have hp : (1 - (n : ℝ)⁻¹) ^ n =
        (1 - (n : ℝ)⁻¹) ^ (n - k) * (1 - (n : ℝ)⁻¹) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    rw [hp, mul_div_cancel_right₀ _ (pow_ne_zero _ hbase)]
  simpa only [div_one] using h.congr' he

private lemma norm_floor_le (x : ℝ) : |(⌊x⌋ : ℝ)| ≤ |x| + 1 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  rw [abs_le]
  constructor
  · have := neg_abs_le x
    linarith
  · exact h1.trans ((le_abs_self x).trans (le_add_of_nonneg_right zero_le_one))

private lemma ratio_pow_le {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (n : ℝ) ^ 2 / (n : ℝ) ^ k ≤ (4 : ℝ) * (1 / 2 : ℝ) ^ k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hn)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn2 (k - 2)
  have he : (n : ℝ) ^ k = (n : ℝ) ^ 2 * (n : ℝ) ^ (k - 2) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [he, div_mul_cancel_left₀ (pow_ne_zero _ hn0.ne')]
  have he2 : (4 : ℝ) * (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ (k - 2))⁻¹ := by
    rw [one_div, inv_pow, ← Nat.sub_add_cancel hk, pow_add]
    norm_num
    ring
  rw [he2]
  exact inv_anti₀ (by positivity) hpow

private lemma square_over_factorial (k : ℕ) :
    (k : ℝ) ^ 2 / (k.factorial : ℝ) =
      (if 2 ≤ k then ((k - 2).factorial : ℝ)⁻¹ else 0) +
      (if 1 ≤ k then ((k - 1).factorial : ℝ)⁻¹ else 0) := by
  rcases k with _ | _ | k
  · norm_num
  · norm_num
  · simp only [Nat.add_sub_cancel,
      show 2 ≤ k + 1 + 1 by omega, show 1 ≤ k + 1 + 1 by omega, ↓reduceIte]
    rw [show k + 1 + 1 - 2 = k by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp

private lemma summable_square_factorial : Summable (fun k : ℕ => (k : ℝ) ^ 2 / (k.factorial : ℝ)) := by
  have h : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹) := by
    simpa using Real.summable_pow_div_factorial 1
  apply (summable_nat_add_iff 2).mp
  have h1 := h
  have h2 := (summable_nat_add_iff 1).mpr h
  convert h1.add h2 using 1
  ext k
  rw [square_over_factorial]
  simp

private lemma scaled_poly_limit {s : ℕ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ s f J)
    (h0 : TendstoUniformlyOn (fun n x => (integerBernstein n f).eval x) f atTop J)
    (ht : TendstoUniformlyOn (fun n x => (derivative^[s] (integerBernstein n f)).eval x)
      (iteratedDerivWithin s f J) atTop J)
    (hz : ∀ i < s, jet f i = 0) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ s * (integerBernstein n f).eval (n : ℝ)⁻¹)
      atTop (𝓝 (jet f s)) := by
  have hj := coeff_stabilizes hs hf h0 ht
  have herr : Tendsto (fun n : ℕ => (n : ℝ) ^ s *
      ((integerBernstein n f).eval (n : ℝ)⁻¹ - f (n : ℝ)⁻¹)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [uniform_abs ht (half_pos hε), hj, eventually_ge_atTop 1] with n hn hjn hnp
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnp)
    have hx : (n : ℝ)⁻¹ ∈ J := by simpa only [Nat.cast_one, one_div] using grid_mem hnp hnp
    have he := error_bound_from_zero_jet hs hf (integerBernstein n f)
      (le_of_lt (half_pos hε)) (fun i hi => hjn i hi.le) (fun x hx => (hn x hx).le) hx
    simp only [Real.dist_eq, sub_zero, abs_mul, abs_pow, Nat.abs_cast]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by positivity))
    have heq : (n : ℝ) ^ s * (ε / 2 * ((n : ℝ)⁻¹) ^ s) = ε / 2 := by
      rw [inv_pow]
      field_simp
    rw [heq]
    exact half_lt_self hε
  have hfval : Tendsto (fun n : ℕ => (n : ℝ) ^ s * f (n : ℝ)⁻¹) atTop (𝓝 (jet f s)) := by
    simpa only [Nat.cast_one, one_div, inv_pow, div_inv_eq_mul, mul_comm] using
      taylor_ratio_limit hf hz (k := 1) Nat.zero_lt_one
  have h := herr.add hfval
  convert h using 1
  · ext n
    ring
  · simp

private noncomputable def layerTerm (f : ℝ → ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then (⌊f ((k : ℝ) / n) * (n.choose k : ℝ)⌋ : ℝ) *
    ((n : ℝ) ^ 2 / (n : ℝ) ^ k) * (1 - (n : ℝ)⁻¹) ^ (n - k) else 0

private lemma layer_sum (f : ℝ → ℝ) (n : ℕ) :
    (∑' k, layerTerm f n k) = (n : ℝ) ^ 2 * (integerBernstein n f).eval (n : ℝ)⁻¹ := by
  rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun k hk => ?_)]
  · simp only [integerBernstein, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub,
      eval_one, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [layerTerm, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), inv_pow]
    ring
  · simp only [Finset.mem_range, not_lt] at hk
    rw [layerTerm, ite_eq_right (by omega)]

private lemma quadratic_global_bound {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f J)
    (hz : ∀ i < 2, jet f i = 0) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ J, |f x| ≤ M * x ^ 2 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn_iteratedDerivWithin le_rfl unique_interval)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 zero_mem_interval)
  refine ⟨M, hM0, ?_⟩
  intro x hx
  have h := taylor_bound_unit hf hM0 (fun t ht => by simpa only [Real.norm_eq_abs] using hM t ht) hx
  have he : jetPoly f 1 = 0 := jet_poly_eq (fun i hi => hz i (by omega))
  simpa only [he, eval_zero, sub_zero] using h

private lemma layer_bound {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ J, |f x| ≤ M * x ^ 2) {n : ℕ} (hn : 2 ≤ n)
    (hzero : ∀ k : ℕ, k < 2 → (⌊f ((k : ℝ) / n) * (n.choose k : ℝ)⌋ : ℝ) = 0) (k : ℕ) :
    |layerTerm f n k| ≤ M * ((k : ℝ) ^ 2 / (k.factorial : ℝ)) + 4 * (1 / 2 : ℝ) ^ k := by
  by_cases hkn : k ≤ n
  · rw [layerTerm, ite_eq_left hkn]
    by_cases hk : k < 2
    · rw [hzero k hk, zero_mul, zero_mul, abs_zero]
      positivity
    · have hk2 : 2 ≤ k := Nat.le_of_not_gt hk
      have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (by omega : 1 ≤ 2) hn)
      have hbase0 : 0 ≤ 1 - (n : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hn1)
      have hbase1 : 1 - (n : ℝ)⁻¹ ≤ 1 := sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 2 / (n : ℝ) ^ k),
        abs_of_nonneg (pow_nonneg hbase0 _)]
      apply le_trans (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ hbase0 hbase1))
      have hc : |(⌊f ((k : ℝ) / n) * (n.choose k : ℝ)⌋ : ℝ)| ≤
          M * ((k : ℝ) / n) ^ 2 * (n.choose k : ℝ) + 1 := by
        apply (norm_floor_le _).trans
        rw [abs_mul, Nat.abs_cast]
        exact add_le_add (mul_le_mul_of_nonneg_right (hf _ (grid_mem hnpos hkn))
          (Nat.cast_nonneg (n.choose k))) le_rfl
      apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
      rw [add_mul, one_mul]
      apply add_le_add _ (ratio_pow_le hn hk2)
      have he : M * ((k : ℝ) / n) ^ 2 * (n.choose k : ℝ) * ((n : ℝ) ^ 2 / (n : ℝ) ^ k) =
          M * (k : ℝ) ^ 2 * ((n.choose k : ℝ) / (n : ℝ) ^ k) := by
        rw [div_pow]
        field_simp
      rw [he]
      have hchoose : (n.choose k : ℝ) / (n : ℝ) ^ k ≤ (k.factorial : ℝ)⁻¹ := by
        apply (div_le_iff₀ (pow_pos (by exact_mod_cast hnpos) _)).mpr
        simpa only [div_eq_mul_inv, mul_comm] using (Nat.choose_le_pow_div k n :
          (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ))
      simpa only [div_eq_mul_inv, mul_assoc] using
        mul_le_mul_of_nonneg_left hchoose (mul_nonneg hM (sq_nonneg (k : ℝ)))
  · rw [layerTerm, ite_eq_right hkn, abs_zero]
    positivity

private lemma initial_floor_eventual {s : ℕ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ s f J)
    (h0 : TendstoUniformlyOn (fun n x => (integerBernstein n f).eval x) f atTop J)
    (ht : TendstoUniformlyOn (fun n x => (derivative^[s] (integerBernstein n f)).eval x)
      (iteratedDerivWithin s f J) atTop J)
    (hz : ∀ i < s, jet f i = 0) :
    ∀ᶠ n : ℕ in atTop,
      (∀ k : ℕ, k < s → (⌊f ((k : ℝ) / n) * (n.choose k : ℝ)⌋ : ℝ) = 0) ∧
      (⌊f ((s : ℝ) / n) * (n.choose s : ℝ)⌋ : ℝ) = jet f s := by
  filter_upwards [coeff_stabilizes hs hf h0 ht, eventually_ge_atTop s] with n hn hsn
  have hl : ∀ k : ℕ, k < s → (⌊f ((k : ℝ) / n) * (n.choose k : ℝ)⌋ : ℝ) = 0 := by
    intro k hk
    apply raw_initial_zero (a := fun j => (⌊f ((j : ℝ) / n) * (n.choose j : ℝ)⌋ : ℝ))
      (hk.le.trans hsn) (fun j hj => ?_) k le_rfl
    change (integerBernstein n f).coeff j = 0
    rw [hn j (hj.trans hk.le), hz j (hj.trans_lt hk)]
  refine ⟨hl, ?_⟩
  rw [← raw_coeff n s _ hsn hl]
  exact hn s le_rfl

private noncomputable def quadraticLimit (k : ℕ) : ℝ :=
  if k < 2 then 0 else if k = 2 then Real.exp (-1) else
    (k : ℝ) ^ 2 / (k.factorial : ℝ) * Real.exp (-1)

private lemma quadratic_term_limit {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f J)
    (hz : ∀ i < 2, jet f i = 0) (hc : jet f 2 = 1)
    (ha : ∀ᶠ n : ℕ in atTop,
      (∀ k : ℕ, k < 2 → (⌊f ((k : ℝ) / n) * (n.choose k : ℝ)⌋ : ℝ) = 0) ∧
      (⌊f ((2 : ℝ) / n) * (n.choose 2 : ℝ)⌋ : ℝ) = jet f 2) (k : ℕ) :
    Tendsto (fun n => layerTerm f n k) atTop (𝓝 (quadraticLimit k)) := by
  by_cases hk : k < 2
  · rw [quadraticLimit, ite_eq_left hk]
    apply tendsto_const_nhds.congr'
    filter_upwards [ha] with n hn
    dsimp [layerTerm]
    split_ifs
    · rw [hn.1 k hk, zero_mul, zero_mul]
    · rfl
  · by_cases he : k = 2
    · subst k
      have h : Tendsto (fun n : ℕ => (1 - (n : ℝ)⁻¹) ^ (n - 2)) atTop
          (𝓝 (quadraticLimit 2)) := by
        simpa [quadraticLimit] using binomial_layer_limit 2
      apply h.congr'
      filter_upwards [ha, eventually_ge_atTop 2] with n hn hnp
      rw [layerTerm, ite_eq_left hnp, Nat.cast_ofNat, hn.2, hc,
        div_self (pow_ne_zero _ (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hnp).ne')),
        one_mul, one_mul]
    · have h := (floor_scaled_limit (lt_of_le_of_ne (Nat.le_of_not_gt hk) (Ne.symm he)) hf hz).mul
        (binomial_layer_limit k)
      rw [quadraticLimit, ite_eq_right hk, ite_eq_right he]
      rw [hc, one_mul] at h
      apply h.congr'
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [layerTerm, ite_eq_left hn]

private lemma quadratic_jet_ne_one {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f J)
    (h0 : TendstoUniformlyOn (fun n x => (integerBernstein n f).eval x) f atTop J)
    (ht : TendstoUniformlyOn (fun n x => (derivative^[2] (integerBernstein n f)).eval x)
      (iteratedDerivWithin 2 f J) atTop J)
    (hz : ∀ i < 2, jet f i = 0) : jet f 2 ≠ 1 := by
  intro hc
  have ha := initial_floor_eventual (by norm_num : 0 < 2) hf h0 ht hz
  obtain ⟨M, hM, hMf⟩ := quadratic_global_bound hf hz
  let bound : ℕ → ℝ := fun k => M * ((k : ℝ) ^ 2 / (k.factorial : ℝ)) + 4 * (1 / 2 : ℝ) ^ k
  have hsum : Summable bound :=
    (summable_square_factorial.mul_left M).add (summable_geometric_two.mul_left 4)
  have hbound : ∀ᶠ n in atTop, ∀ k, ‖layerTerm f n k‖ ≤ bound k := by
    filter_upwards [ha, eventually_ge_atTop 2] with n hn hnp k
    exact layer_bound hM hMf hnp hn.1 k
  have hlim (k : ℕ) := quadratic_term_limit hf hz hc ha k
  have hl := tendsto_tsum_of_dominated_convergence hsum hlim hbound
  have hp := scaled_poly_limit (by norm_num : 0 < 2) hf h0 ht hz
  have heq : (∑' k, quadraticLimit k) = 1 := by
    rw [hc] at hp
    simp_rw [layer_sum] at hl
    exact tendsto_nhds_unique hl hp
  have hsumq : Summable quadraticLimit := by
    apply hsum.of_norm_bounded
    intro k
    exact le_of_tendsto (hlim k).norm (hbound.mono fun n hn => hn k)
  have hnonneg (k : ℕ) : 0 ≤ quadraticLimit k := by
    unfold quadraticLimit
    split_ifs <;> positivity
  have hfinite := hsumq.sum_le_tsum (Finset.range 5) (fun k _ => hnonneg k)
  rw [heq] at hfinite
  have hh : (19 / 6 : ℝ) * Real.exp (-1) ≤ 1 := by
    norm_num [quadraticLimit, Finset.sum_range_succ, Nat.factorial] at hfinite
    linarith
  have he : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hm := mul_le_mul_of_nonneg_right hh (Real.exp_pos 1).le
  nlinarith [Real.exp_one_lt_three]

private lemma quadratic_jet_zero {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f J)
    (h0 : TendstoUniformlyOn (fun n x => (integerBernstein n f).eval x) f atTop J)
    (ht : TendstoUniformlyOn (fun n x => (derivative^[2] (integerBernstein n f)).eval x)
      (iteratedDerivWithin 2 f J) atTop J)
    (hz : ∀ i < 2, jet f i = 0) : jet f 2 = 0 := by
  obtain ⟨⟨z, hzval⟩, hl, hu⟩ := floor_constraint (by norm_num : 0 < 2) hf h0 ht hz
  have hne := quadratic_jet_ne_one hf h0 ht hz
  norm_num [hzval] at hl hu
  have hz0 : (0 : ℝ) ≤ z := by linarith
  have hz1 : (z : ℝ) ≤ 1 := by linarith
  have hzint0 : 0 ≤ z := by exact_mod_cast hz0
  have hzint1 : z ≤ 1 := by exact_mod_cast hz1
  have hznot : z ≠ 1 := by intro h; apply hne; rw [hzval, h]; norm_num
  have he : z = 0 := by omega
  rw [hzval, he]
  norm_num

private lemma normalized_jets_zero {s : ℕ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ s f J)
    (h0 : TendstoUniformlyOn (fun n x => (integerBernstein n f).eval x) f atTop J)
    (ht : TendstoUniformlyOn (fun n x => (derivative^[s] (integerBernstein n f)).eval x)
      (iteratedDerivWithin s f J) atTop J)
    (hz0 : jet f 0 = 0) (hz1 : jet f 1 = 0) : ∀ i ≤ s, jet f i = 0 := by
  have hall := all_derivatives_converge hs hf h0 ht
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro his
    rcases i with _ | _ | i
    · exact hz0
    · exact hz1
    have hz : ∀ k < i + 1 + 1, jet f k = 0 := fun k hk => ih k hk (hk.le.trans his)
    have hfi : ContDiffOn ℝ (i + 1 + 1 : ℕ) f J := hf.of_le (by exact_mod_cast his)
    have hti := hall (i + 1 + 1) his
    rcases i with _ | i
    · exact quadratic_jet_zero hfi h0 hti hz
    · obtain ⟨hc, hl, hu⟩ := floor_constraint (by omega : 0 < i + 1 + 1 + 1) hfi h0 hti hz
      exact high_jet_zero (by omega) hc hl hu

private lemma normalized_grid_nonneg {s : ℕ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ s f J)
    (h0 : TendstoUniformlyOn (fun n x => (integerBernstein n f).eval x) f atTop J)
    (ht : TendstoUniformlyOn (fun n x => (derivative^[s] (integerBernstein n f)).eval x)
      (iteratedDerivWithin s f J) atTop J)
    (hz : ∀ i ≤ s, jet f i = 0) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ s, 0 ≤ f ((k : ℝ) / n) := by
  filter_upwards [coeff_stabilizes hs hf h0 ht, eventually_ge_atTop s] with n hn hsn k hks
  have ha : (⌊f ((k : ℝ) / n) * (n.choose k : ℝ)⌋ : ℝ) = 0 := by
    apply raw_initial_zero (a := fun j => (⌊f ((j : ℝ) / n) * (n.choose j : ℝ)⌋ : ℝ))
      hsn (fun j hj => ?_) k hks
    change (integerBernstein n f).coeff j = 0
    rw [hn j hj, hz j hj]
  have hfloor := Int.floor_le (f ((k : ℝ) / n) * (n.choose k : ℝ))
  rw [ha] at hfloor
  exact nonneg_of_mul_nonneg_left hfloor (by exact_mod_cast Nat.choose_pos (hks.trans hsn))

private lemma left_endpoint {s : ℕ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ s f J)
    (h0 : TendstoUniformlyOn (fun n x => (integerBernstein n f).eval x) f atTop J)
    (ht : TendstoUniformlyOn (fun n x => (derivative^[s] (integerBernstein n f)).eval x)
      (iteratedDerivWithin s f J) atTop J) :
    (∀ i, 2 ≤ i → i ≤ s → iteratedDerivWithin i f J 0 = 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ s,
      f 0 + ((k : ℝ) / n) * derivWithin f J 0 ≤ f ((k : ℝ) / n) := by
  obtain ⟨n, hn⟩ := (coeff_stabilizes hs hf h0 ht).exists
  obtain ⟨a, ha⟩ := integer_coeff f n 0
  obtain ⟨b, hb⟩ := integer_coeff f n 1
  have ha0 : jet f 0 = (a : ℝ) := (hn 0 (Nat.zero_le _)).symm.trans ha
  have hb1 : jet f 1 = (b : ℝ) := (hn 1 hs).symm.trans hb
  have hfa : f 0 = (a : ℝ) := by simpa only [jet_zero] using ha0
  have hfb : derivWithin f J 0 = (b : ℝ) := by simpa only [jet_one] using hb1
  let g : ℝ → ℝ := fun x => f x - ((a : ℝ) + (b : ℝ) * x)
  have hg : ContDiffOn ℝ s g J := hf.sub (by fun_prop)
  obtain ⟨hg0, hgt⟩ := sub_affine_convergence hf a b h0 ht
  have hz0 : jet g 0 = 0 := by simp [jet_zero, g, hfa]
  have hz1 : jet g 1 = 0 := by
    rw [jet_eq_div, sub_affine_deriv hf hs (a : ℝ) (b : ℝ) zero_mem_interval]
    simp only [Nat.factorial_one, Nat.cast_one, div_one, iteratedDerivWithin_one]
    simp [hfb]
  have hz := normalized_jets_zero hs hg hg0 hgt hz0 hz1
  constructor
  · intro i hi his
    have h := hz i his
    rw [jet_eq_div, div_eq_zero_iff] at h
    have hd : iteratedDerivWithin i g J 0 = 0 := h.resolve_right
      (by exact_mod_cast i.factorial_ne_zero)
    rw [sub_affine_deriv hf his (a : ℝ) (b : ℝ) zero_mem_interval] at hd
    simpa only [show i ≠ 0 by omega, show i ≠ 1 by omega, ↓reduceIte, sub_zero] using hd
  · have hgrid := normalized_grid_nonneg hs hg hg0 hgt hz
    filter_upwards [hgrid] with m hm k hk
    have he := hm k hk
    dsimp [g] at he
    rw [hfa, hfb, mul_comm ((k : ℝ) / m)]
    exact sub_nonneg.mp he

private lemma reflected_mem {x : ℝ} (hx : x ∈ J) : 1 - x ∈ J := by
  constructor <;> linarith [hx.1, hx.2]

private lemma reflected_deriv (f : ℝ → ℝ) (i : ℕ) (x : ℝ) :
    iteratedDerivWithin i (fun x => f (1 - x)) J x =
      (-1 : ℝ) ^ i * iteratedDerivWithin i f J (1 - x) := by
  rw [iteratedDerivWithin_comp_const_sub]
  have he : (1 : ℝ) +ᵥ -J = J := by
    ext t
    simp only [Set.mem_vadd_set, Set.mem_neg, Set.mem_Icc]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change 0 ≤ 1 + y ∧ 1 + y ≤ 1
      constructor <;> linarith [hy.1, hy.2]
    · intro ht
      refine ⟨t - 1, ?_, ?_⟩
      · constructor <;> linarith [ht.1, ht.2]
      · change 1 + (t - 1) = t
        ring
  rw [he]
  rfl

private lemma integerBernstein_reflect {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) :
    integerBernstein n (fun x => f (1 - x)) = (integerBernstein n f).comp (1 - X) := by
  rw [integerBernstein, integerBernstein, Polynomial.sum_comp]
  conv_rhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hidx : n + 1 - 1 - k = n - k := by omega
  rw [hidx]
  have he : 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hkn, sub_div, div_self (by exact_mod_cast hn.ne')]
  rw [he, Nat.choose_symm hkn]
  simp only [mul_comp, pow_comp, sub_comp, one_comp, X_comp, C_comp,
    sub_sub_cancel, Nat.sub_sub_self hkn]
  ring

private lemma reflected_convergence {s : ℕ} {f : ℝ → ℝ}
    (h0 : TendstoUniformlyOn (fun n x => (integerBernstein n f).eval x) f atTop J)
    (ht : TendstoUniformlyOn (fun n x => (derivative^[s] (integerBernstein n f)).eval x)
      (iteratedDerivWithin s f J) atTop J) :
    TendstoUniformlyOn (fun n x => (integerBernstein n (fun t => f (1 - t))).eval x)
      (fun t => f (1 - t)) atTop J ∧
    TendstoUniformlyOn
      (fun n x => (derivative^[s] (integerBernstein n (fun t => f (1 - t)))).eval x)
      (iteratedDerivWithin s (fun t => f (1 - t)) J) atTop J := by
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [uniform_abs h0 hε, eventually_ge_atTop 1] with n hn hnp x hx
    rw [integerBernstein_reflect hnp, eval_comp, eval_sub, eval_one, eval_X, Real.dist_eq,
      abs_sub_comm]
    exact hn _ (reflected_mem hx)
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [uniform_abs ht hε, eventually_ge_atTop 1] with n hn hnp x hx
    rw [integerBernstein_reflect hnp, iterate_derivative_comp_one_sub_X,
      eval_mul, eval_pow, eval_neg, eval_one, eval_comp, eval_sub, eval_one, eval_X,
      reflected_deriv, Real.dist_eq, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_sub_comm]
    exact hn _ (reflected_mem hx)

private lemma right_endpoint {s : ℕ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ s f J)
    (h0 : TendstoUniformlyOn (fun n x => (integerBernstein n f).eval x) f atTop J)
    (ht : TendstoUniformlyOn (fun n x => (derivative^[s] (integerBernstein n f)).eval x)
      (iteratedDerivWithin s f J) atTop J) :
    (∀ i, 2 ≤ i → i ≤ s → iteratedDerivWithin i f J 1 = 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, n - s ≤ k →
      f 1 - (1 - (k : ℝ) / n) * derivWithin f J 1 ≤ f ((k : ℝ) / n) := by
  let g : ℝ → ℝ := fun x => f (1 - x)
  have hg : ContDiffOn ℝ s g J := hf.comp (by fun_prop) (fun x hx => reflected_mem hx)
  obtain ⟨hg0, hgt⟩ := reflected_convergence h0 ht
  obtain ⟨hzero, hgrid⟩ := left_endpoint hs hg hg0 hgt
  constructor
  · intro i hi his
    have h := hzero i hi his
    rw [reflected_deriv, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num))
  · filter_upwards [hgrid, eventually_ge_atTop s] with n hn hsn k hkn hks
    have hnk : n - k ≤ s := by omega
    have he := hn (n - k) hnk
    have hder : derivWithin g J 0 = -derivWithin f J 1 := by
      simpa only [iteratedDerivWithin_one, pow_one, sub_zero, neg_one_mul] using
        reflected_deriv f 1 0
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hs hsn).ne'
    have hx : ((n - k : ℕ) : ℝ) / n = 1 - (k : ℝ) / n := by
      rw [Nat.cast_sub hkn, sub_div, div_self hn0]
    rw [hder] at he
    dsimp [g] at he
    rw [sub_zero, hx, sub_sub_cancel, mul_neg, ← sub_eq_add_neg] at he
    exact he

end IntegerBernsteinProof

/-- Let `s > 0` and let `f` be `C^s` on `[0, 1]`. Suppose the integer Bernstein polynomials
of `f` converge uniformly there to `f` and their `s`th derivatives converge uniformly there to the
`s`th derivative of `f` within the interval. Then all derivatives of orders `2` through `s`
vanish at both endpoints. There is a positive `n₀ ≥ s` such that for every `n ≥ n₀` the
tangent line at `0` lies at or below `f (k / n)` for `1 ≤ k ≤ s`, and the tangent line
at `1` does so for `n - s ≤ k < n`. Derivatives of `f` are taken within `[0, 1]`. -/
public theorem integerBernstein_simultaneous_necessary (s : ℕ) (hs : 0 < s) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ s f (Set.Icc 0 1))
    (h₀ : TendstoUniformlyOn (fun n x => (integerBernstein n f).eval x)
      f atTop (Set.Icc 0 1))
    (hₛ : TendstoUniformlyOn
      (fun n x => (Polynomial.derivative^[s] (integerBernstein n f)).eval x)
      (iteratedDerivWithin s f (Set.Icc 0 1)) atTop (Set.Icc 0 1)) :
    (∀ i : ℕ, 2 ≤ i → i ≤ s →
      iteratedDerivWithin i f (Set.Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin i f (Set.Icc 0 1) 1 = 0) ∧
    ∃ n₀ : ℕ, 0 < n₀ ∧ s ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∀ k : ℕ, 1 ≤ k → k ≤ s →
        f 0 + ((k : ℝ) / n) * derivWithin f (Set.Icc 0 1) 0 ≤ f ((k : ℝ) / n)) ∧
      (∀ k : ℕ, n - s ≤ k → k < n →
        f 1 - (1 - (k : ℝ) / n) * derivWithin f (Set.Icc 0 1) 1 ≤ f ((k : ℝ) / n)) := by
  obtain ⟨hl, hlg⟩ := IntegerBernsteinProof.left_endpoint hs hf h₀ hₛ
  obtain ⟨hr, hrg⟩ := IntegerBernsteinProof.right_endpoint hs hf h₀ hₛ
  refine ⟨fun i hi his => ⟨hl i hi his, hr i hi his⟩, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlg.and hrg)
  refine ⟨max N s, lt_of_lt_of_le hs (le_max_right _ _), le_max_right _ _, ?_⟩
  intro n hn
  have h := hN n ((le_max_left _ _).trans hn)
  exact ⟨fun k _ hk => h.1 k hk, fun k hk hkn => h.2 k hkn.le hk⟩

end Polynomial
