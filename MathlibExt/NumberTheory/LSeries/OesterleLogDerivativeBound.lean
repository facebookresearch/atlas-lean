/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleEulerValueBound
public import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Oesterlé's (3.5.3): the logarithmic derivative of the partial Euler product at `s = 1`

Under Oesterlé's condition (C2), let `V ≥ e²` and `P` be a finite set of primes below `U`, with
`α'_p = β'_p = 0` for every `p ∈ P`, and suppose that among the primes below `U` outside `P`, all
Euler factors are identically one except possibly at a single prime, which must be at least `V`
(`MetaMathlibExt.OesterleFundamentalIdentity.LocalShapeBelow`). Then
`Re (G'(U, 1) / G(U, 1)) ≥ ∑_{p ∈ P} Re (G_p'(1) / G_p(1)) - 4 V^{-1/2} log V / (1 - V^{-1})`
(`MetaMathlibExt.OesterleFundamentalIdentity.re_logDeriv_partialEuler_one_ge`).
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Complex

variable {α β α' β' : ℕ → ℂ}

-- Real parts of `x / (1 + x)` for `‖x‖ ≤ r < 1`.
private lemma re_div_one_add_bounds {x : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) (hr : r < 1) :
    -(r / (1 - r)) ≤ (x / (1 + x)).re ∧ -(r / (1 + r)) ≤ (-x / (1 + x)).re := by
  have hn := Complex.sq_norm x
  rw [Complex.normSq_apply] at hn
  have hxr : x.re * x.re + x.im * x.im ≤ r ^ 2 := by
    rw [← hn]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hx
  have hre : |x.re| ≤ r := (Complex.abs_re_le_norm x).trans hx
  have hpos : 0 < (1 + x.re) * (1 + x.re) + x.im * x.im := by
    have : -r ≤ x.re := (abs_le.1 hre).1
    nlinarith [mul_self_nonneg x.im]
  have e1 : (x / (1 + x)).re = (x.re * (1 + x.re) + x.im * x.im) /
      ((1 + x.re) * (1 + x.re) + x.im * x.im) := by
    rw [Complex.div_re, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add]
    rw [← add_div]
  have e2 : (-x / (1 + x)).re = -((x.re * (1 + x.re) + x.im * x.im) /
      ((1 + x.re) * (1 + x.re) + x.im * x.im)) := by
    rw [neg_div, neg_re, e1]
  rw [e1, e2]
  have h1r : 0 < 1 - r := by linarith
  have ha := abs_le.1 hre
  constructor
  · rw [neg_le, ← neg_div, div_le_div_iff₀ hpos h1r]
    nlinarith [mul_nonneg (by linarith : 0 ≤ r + x.re) (by linarith : 0 ≤ 1 + x.re),
      mul_self_nonneg x.im]
  · rw [neg_le_neg_iff, div_le_div_iff₀ hpos (by linarith)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ r - x.re) h1r.le]


-- The factor `z ↦ 1 + c p^{-z}`.
@[irreducible] private noncomputable def oneAddCpow (p : ℕ) (c z : ℂ) : ℂ := 1 + c * (p : ℂ) ^ (-z)

-- The derivative of a factor `1 + c p^{-s}`.
private lemma hasDerivAt_one_add_cpow (c : ℂ) {p : ℕ} (hp : p.Prime) (s : ℂ) :
    HasDerivAt (oneAddCpow p c)
      (-(Real.log p : ℂ) * (c * (p : ℂ) ^ (-s))) s := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h := ((hasDerivAt_id s).neg.const_cpow (c := (p : ℂ)) (Or.inl hp0)).const_mul c
    |>.const_add 1
  convert h using 1
  · funext z; unfold oneAddCpow; rfl
  · rw [ofReal_log (Nat.cast_nonneg p), ofReal_natCast]
    simp only [id, Pi.neg_apply]
    ring

-- Bounds at `s = 1` for one factor, with `r = p^{-1/2}`.
private lemma factor_facts {c : ℂ} {p : ℕ} (hp : p.Prime) (hc : ‖c‖ ≤ √p) :
    ‖c * (p : ℂ) ^ (-(1 : ℂ))‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      1 + c * (p : ℂ) ^ (-(1 : ℂ)) ≠ 0 := by
  have h := norm_coeff_mul_cpow_le hp hc 1
  rw [one_re] at h
  have h' : ‖c * (p : ℂ) ^ (-(1 : ℂ))‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
    convert h using 2; norm_num
  refine ⟨h', fun h0 => ?_⟩
  have hr1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)
  have : c * (p : ℂ) ^ (-(1 : ℂ)) = -1 := by linear_combination h0
  rw [this, norm_neg, norm_one] at h'
  linarith

-- The real part of the logarithmic derivative of `G_p` at `1` is at least
-- `-4 p^{-1/2} log p / (1 - p^{-1})` (public helper, also used for Oesterlé's constant `c₇`).
lemma re_logDeriv_eulerFactor_ge
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {p : ℕ} (hp : p.Prime) :
    eulerFactor α β α' β' p 1 ≠ 0 ∧ DifferentiableAt ℂ (eulerFactor α β α' β' p) 1 ∧
      -(4 * (p : ℝ) ^ (-(1 / 2 : ℝ)) / (1 - (p : ℝ)⁻¹) * Real.log p) ≤
        (logDeriv (eulerFactor α β α' β' p) 1).re := by
  obtain ⟨ha, hb, ha', hb'⟩ := hC2 p hp
  set r := (p : ℝ) ^ (-(1 / 2 : ℝ))
  obtain ⟨n1, z1⟩ := factor_facts hp ha
  obtain ⟨n2, z2⟩ := factor_facts hp hb
  obtain ⟨n3, z3⟩ := factor_facts hp ha'
  obtain ⟨n4, z4⟩ := factor_facts hp hb'
  have hr1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)
  have hr0 : 0 ≤ r := by positivity
  have hL : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hfun : eulerFactor α β α' β' p = (oneAddCpow p (α p) * oneAddCpow p (β p)) /
      (oneAddCpow p (α' p) * oneAddCpow p (β' p)) := by
    funext z; simp only [Pi.mul_apply, Pi.div_apply]; unfold oneAddCpow; rfl
  have hd : ∀ c, DifferentiableAt ℂ (oneAddCpow p c) 1 := fun c =>
    (hasDerivAt_one_add_cpow c hp 1).differentiableAt
  have hv : ∀ c, oneAddCpow p c 1 = 1 + c * (p : ℂ) ^ (-(1 : ℂ)) := fun c => by
    unfold oneAddCpow; rfl
  have hl : ∀ c, logDeriv (oneAddCpow p c) 1 =
      -(Real.log p : ℂ) * ((c * (p : ℂ) ^ (-(1 : ℂ))) / (1 + c * (p : ℂ) ^ (-(1 : ℂ)))) :=
    fun c => by
      rw [logDeriv_apply, (hasDerivAt_one_add_cpow c hp 1).deriv, hv]
      ring
  have hnum : (oneAddCpow p (α p) * oneAddCpow p (β p)) 1 ≠ 0 := by
    rw [Pi.mul_apply, hv, hv]; exact mul_ne_zero z1 z2
  have hden : (oneAddCpow p (α' p) * oneAddCpow p (β' p)) 1 ≠ 0 := by
    rw [Pi.mul_apply, hv, hv]; exact mul_ne_zero z3 z4
  have hdiff : DifferentiableAt ℂ ((oneAddCpow p (α p) * oneAddCpow p (β p)) /
      (oneAddCpow p (α' p) * oneAddCpow p (β' p))) 1 := by
    change DifferentiableAt ℂ (fun y => (oneAddCpow p (α p) * oneAddCpow p (β p)) y /
      (oneAddCpow p (α' p) * oneAddCpow p (β' p)) y) 1
    exact ((hd _).mul (hd _)).div ((hd _).mul (hd _)) hden
  refine ⟨by rw [hfun, Pi.div_apply]; exact div_ne_zero hnum hden, by rw [hfun]; exact hdiff, ?_⟩
  rw [hfun, logDeriv_div _ hnum hden ((hd _).mul (hd _)) ((hd _).mul (hd _)),
    logDeriv_mul _ (by rw [hv]; exact z1) (by rw [hv]; exact z2) (hd _) (hd _),
    logDeriv_mul _ (by rw [hv]; exact z3) (by rw [hv]; exact z4) (hd _) (hd _), hl, hl, hl, hl]
  obtain ⟨-, b1⟩ := re_div_one_add_bounds n1 hr1
  obtain ⟨-, b2⟩ := re_div_one_add_bounds n2 hr1
  obtain ⟨b3, -⟩ := re_div_one_add_bounds n3 hr1
  obtain ⟨b4, -⟩ := re_div_one_add_bounds n4 hr1
  have hre : ∀ w : ℂ, (-(Real.log p : ℂ) * w).re = -(Real.log p * w.re) := fun w => by
    rw [neg_mul, neg_re, re_ofReal_mul]
  simp only [sub_re, add_re, hre]
  rw [neg_div, neg_re] at b1 b2
  have hrr : r ^ 2 = (p : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    norm_num [Real.rpow_neg_one]
  have hkey : 4 * r / (1 - (p : ℝ)⁻¹) = r / (1 + r) + r / (1 + r) + r / (1 - r) + r / (1 - r) := by
    rw [← hrr]
    have h1 : 1 - r ≠ 0 := by linarith
    have h2 : 1 + r ≠ 0 := by linarith
    have h3 : 1 - r ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring
  have hsum := mul_le_mul_of_nonneg_left (by linarith : -(r / (1 + r)) - r / (1 + r) -
      r / (1 - r) - r / (1 - r) ≤
      -((α p * (p : ℂ) ^ (-(1 : ℂ))) / (1 + α p * (p : ℂ) ^ (-(1 : ℂ)))).re -
      ((β p * (p : ℂ) ^ (-(1 : ℂ))) / (1 + β p * (p : ℂ) ^ (-(1 : ℂ)))).re +
      ((α' p * (p : ℂ) ^ (-(1 : ℂ))) / (1 + α' p * (p : ℂ) ^ (-(1 : ℂ)))).re +
      ((β' p * (p : ℂ) ^ (-(1 : ℂ))) / (1 + β' p * (p : ℂ) ^ (-(1 : ℂ)))).re) hL
  rw [hkey]
  nlinarith [hsum]


-- `x ↦ 4 x^{-1/2} log x / (1 - x^{-1})` is antitone on `[e², ∞)`.
private lemma alpha3_anti {x y : ℝ} (hx : Real.exp 2 ≤ x) (hxy : x ≤ y) :
    4 * y ^ (-(1 / 2 : ℝ)) / (1 - y⁻¹) * Real.log y ≤
      4 * x ^ (-(1 / 2 : ℝ)) / (1 - x⁻¹) * Real.log x := by
  have he : (1 : ℝ) < Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  have hx1 : 1 < x := he.trans_le hx
  have hy1 : 1 < y := hx1.trans_le hxy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  -- the factor `x^{-1/2} log x = 2 log √x / √x`
  have hsq : ∀ z : ℝ, 0 < z → z ^ (-(1 / 2 : ℝ)) * Real.log z =
      2 * (Real.log (√z) / √z) := fun z hz => by
    rw [Real.rpow_neg hz.le, ← Real.sqrt_eq_rpow, Real.log_sqrt hz.le]
    field_simp
  have hex : Real.exp 1 ≤ √x := by
    rw [Real.le_sqrt (Real.exp_pos 1).le hx0.le, ← Real.exp_nat_mul]
    norm_num
    exact hx
  have h1 : y ^ (-(1 / 2 : ℝ)) * Real.log y ≤ x ^ (-(1 / 2 : ℝ)) * Real.log x := by
    rw [hsq y hy0, hsq x hx0]
    have := Real.log_div_self_antitoneOn (Set.mem_Ici.2 hex)
      (Set.mem_Ici.2 (hex.trans (Real.sqrt_le_sqrt hxy))) (Real.sqrt_le_sqrt hxy)
    linarith
  have h2 : (1 - y⁻¹)⁻¹ ≤ (1 - x⁻¹)⁻¹ := by
    have hxi : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx1
    have hyx : y⁻¹ ≤ x⁻¹ := inv_anti₀ hx0 hxy
    exact inv_anti₀ (by linarith) (by linarith)
  have hp1 : 0 ≤ y ^ (-(1 / 2 : ℝ)) * Real.log y := by
    have := Real.log_nonneg hy1.le; positivity
  have hp2 : 0 ≤ (1 - x⁻¹)⁻¹ := by
    have : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx1
    exact inv_nonneg.2 (by linarith)
  calc 4 * y ^ (-(1 / 2 : ℝ)) / (1 - y⁻¹) * Real.log y =
        4 * ((y ^ (-(1 / 2 : ℝ)) * Real.log y) * (1 - y⁻¹)⁻¹) := by ring
    _ ≤ 4 * ((x ^ (-(1 / 2 : ℝ)) * Real.log x) * (1 - x⁻¹)⁻¹) := by
        gcongr ?_ * ?_
        · exact mul_le_mul h1 h2 (inv_nonneg.2 (by
            have : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy1
            linarith)) (by have := Real.log_nonneg hx1.le; positivity)
    _ = 4 * x ^ (-(1 / 2 : ℝ)) / (1 - x⁻¹) * Real.log x := by ring

/-- **Oesterlé's (3.5.3).** Let `α_p, β_p, α'_p, β'_p` satisfy Oesterlé's condition (C2),
`|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p`, let `G_p` be the Euler factors and
`G(U, s) = ∏_{p<U} G_p(s)` the partial Euler product. Let `V ≥ e²` and `P` be a finite set of
primes below `U`, with `α'_p = β'_p = 0` for every `p ∈ P`. Among the primes below `U` outside
`P`, all factors are identically one except possibly at a single prime, which must be at least `V`
(`LocalShapeBelow`). Then
`Re (G'(U, 1) / G(U, 1)) ≥ ∑_{p ∈ P} Re (G_p'(1) / G_p(1)) - α₃` with
`α₃ = 4 V^{-1/2} / (1 - V^{-1}) · log V`, where `'` is the derivative in `s`.

Each factor contributes `log p · Re (∓x / (1 + x))` with `|x| ≤ p^{-1/2}`, so the factor at a
prime `p₀ ≥ V` outside `P` has real logarithmic derivative at least
`-4 p₀^{-1/2} log p₀ / (1 - p₀^{-1}) ≥ -α₃`, the function being decreasing for `p₀ ≥ e²`
(recomputed; the hypothesis `V ≥ e²` is not printed in the source).

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, (3.5.3) (p. 318), with `P(d)` restricted
to the primes below `U`. -/
theorem re_logDeriv_partialEuler_one_ge
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {P : Finset ℕ} {U V : ℝ} (hV : Real.exp 2 ≤ V) (hshape : LocalShapeBelow α β α' β' P U V) :
    (∑ p ∈ P, (deriv (eulerFactor α β α' β' p) 1 / eulerFactor α β α' β' p 1).re) -
        4 * V ^ (-(1 / 2 : ℝ)) / (1 - V⁻¹) * Real.log V ≤
      (deriv (partialEuler α β α' β' U) 1 / partialEuler α β α' β' U 1).re := by
  classical
  obtain ⟨hP, hrest, huniq⟩ := hshape
  have he : (1 : ℝ) < Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  have hV1 : 1 < V := he.trans_le hV
  set S := (Finset.range ⌈U⌉₊).filter Nat.Prime
  have hPS : P ⊆ S := fun p hp => by
    obtain ⟨hpp, hpU, -⟩ := hP p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_ceil.2 hpU), hpp⟩
  have hfact : ∀ p ∈ S, eulerFactor α β α' β' p 1 ≠ 0 ∧
      DifferentiableAt ℂ (eulerFactor α β α' β' p) 1 ∧
      -(4 * (p : ℝ) ^ (-(1 / 2 : ℝ)) / (1 - (p : ℝ)⁻¹) * Real.log p) ≤
        (logDeriv (eulerFactor α β α' β' p) 1).re := fun p hp =>
    re_logDeriv_eulerFactor_ge hC2 (Finset.mem_filter.1 hp).2
  have hprod : partialEuler α β α' β' U = ∏ p ∈ S, eulerFactor α β α' β' p := by
    funext z; simp only [partialEuler, Finset.prod_apply, S]
  rw [← logDeriv_apply, hprod, logDeriv_prod (fun p hp => (hfact p hp).1)
    (fun p hp => (hfact p hp).2.1), ← Finset.sum_sdiff hPS, add_re, re_sum, re_sum]
  set A := (S \ P).filter fun p : ℕ => ¬ ∀ s, eulerFactor α β α' β' p s = 1
  have hA : A.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    simp only [A, S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range, Nat.lt_ceil] at hp hq
    exact huniq p q hp.1.1.2 hq.1.1.2 hp.1.1.1 hq.1.1.1 hp.1.2 hq.1.2 hp.2 hq.2
  have hzero : ∀ p ∈ (S \ P).filter (fun p : ℕ => ¬ ¬ ∀ s, eulerFactor α β α' β' p s = 1),
      (logDeriv (eulerFactor α β α' β' p) 1).re = 0 := by
    intro p hp
    have : eulerFactor α β α' β' p = fun _ => 1 := funext (not_not.1 (Finset.mem_filter.1 hp).2)
    rw [this, logDeriv_apply, deriv_const]
    simp
  rw [← Finset.sum_filter_add_sum_filter_not (S \ P)
    (fun p : ℕ => ¬ ∀ s, eulerFactor α β α' β' p s = 1), Finset.sum_eq_zero hzero, add_zero]
  have hAbound : -(4 * V ^ (-(1 / 2 : ℝ)) / (1 - V⁻¹) * Real.log V) ≤
      ∑ p ∈ A, (logDeriv (eulerFactor α β α' β' p) 1).re := by
    have hα₃ : 0 ≤ 4 * V ^ (-(1 / 2 : ℝ)) / (1 - V⁻¹) * Real.log V := by
      have : V⁻¹ < 1 := inv_lt_one_of_one_lt₀ hV1
      have := Real.log_nonneg hV1.le
      exact mul_nonneg (div_nonneg (by positivity) (by linarith)) this
    rcases Finset.card_le_one_iff_subset_singleton.1 hA with ⟨p₀, hp₀⟩
    rcases Finset.subset_singleton_iff.1 hp₀ with h | h
    · rw [h, Finset.sum_empty]; linarith
    · have hmem : p₀ ∈ A := by rw [h]; exact Finset.mem_singleton_self p₀
      have hS : p₀ ∈ S := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hmem).1).1
      have hnP : p₀ ∉ P := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hmem).1).2
      have hS' := Finset.mem_filter.1 hS
      have hVp : V ≤ (p₀ : ℝ) :=
        (hrest p₀ hS'.2 (Nat.lt_ceil.1 (Finset.mem_range.1 hS'.1)) hnP).resolve_right
          (Finset.mem_filter.1 hmem).2
      rw [h, Finset.sum_singleton]
      exact le_trans (neg_le_neg (alpha3_anti hV hVp)) (hfact p₀ hS).2.2
  simp only [logDeriv_apply] at hAbound ⊢
  linarith

end OesterleFundamentalIdentity
end MetaMathlibExt
