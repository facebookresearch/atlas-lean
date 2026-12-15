/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.GammaLIntegral
public import MathlibExt.Probability.Distributions.WicksellKibble
public import Mathlib.Probability.HasLaw

import MathlibExt.Probability.Distributions.NegativeBinomial
import MathlibExt.Probability.Distributions.GammaMoments
import MathlibExt.Probability.Distributions.Gamma
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Moments.Covariance

/-!
# Beta-value density under the Wicksell–Kibble bivariate gamma law

The Bessel expansion is a negative-binomial mixture of products of gamma laws. Taking a marginal
sums an exponential series, and the mixture moments give the covariance. For the ratio, translate
to the sum coordinate, then scale the first coordinate at each positive sum. The resulting gamma
integrals sum by the negative-binomial normalization at shape `α + 1 / 2`. The mixture proof and
the measure-level argument are derived here.

## References

* [L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, *A statistical model for the
  analysis of beta values in DNA methylation studies* (Propositions 1–2, Eqs. (6)–(10),
  pp. 3–4)][weinhold2016betavalues].
-/

@[expose] public section

namespace WantedExt.Biology.WicksellKibbleBetaValueWanted

open MeasureTheory ProbabilityTheory Set Filter
open ProbabilityTheory.WicksellKibble (jointPDF ratioPDFReal)
open scoped ENNReal BigOperators Topology

private noncomputable def weight (a r : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma (a + k) / ((k.factorial : ℝ) * Real.Gamma a) * (1 - r) ^ a * r ^ k

private theorem weight_eq_nb {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    weight a r k = negBinomialReal a (a * r / (1 - r)) k := by
  have hH : 0 < 1 - r := sub_pos.mpr hr1
  have hne : a + a * r / (1 - r) ≠ 0 := (add_pos_of_pos_of_nonneg ha
    (div_nonneg (mul_nonneg ha.le hr) hH.le)).ne'
  have e₁ : a / (a + a * r / (1 - r)) = 1 - r := by
    apply (div_eq_iff hne).mpr
    field_simp [hH.ne']
    ring
  have e₂ : a * r / (1 - r) / (a + a * r / (1 - r)) = r := by
    apply (div_eq_iff hne).mpr
    field_simp [hH.ne']
    ring
  rw [weight, negBinomialReal, e₁, e₂, ProbabilityTheory.Gamma_add_nat_eq ha]
  field_simp [(Real.Gamma_pos_of_pos ha).ne']

private theorem shape_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < a + k :=
  add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)

private theorem weight_nonneg {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    0 ≤ weight a r k := by
  rw [weight_eq_nb ha hr hr1]
  exact negBinomialReal_nonneg ha (div_nonneg (mul_nonneg ha.le hr) (sub_pos.mpr hr1).le) k

private theorem hasSum_weight {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hr1 : r < 1) :
    HasSum (weight a r) 1 := by
  rw [show weight a r = _ from funext (weight_eq_nb ha hr hr1)]
  exact hasSum_negBinomialReal ha (div_nonneg (mul_nonneg ha.le hr) (sub_pos.mpr hr1).le)

private noncomputable def gammaTerm (a H x : ℝ) : ℝ :=
  H ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(H * x))

private noncomputable def positivePDF (a H x : ℝ) : ℝ≥0∞ :=
  if 0 < x then ENNReal.ofReal (gammaTerm a H x) else 0

private theorem measurable_positivePDF (a H : ℝ) : Measurable (positivePDF a H) := by
  unfold positivePDF gammaTerm
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private theorem positivePDF_ae (a H : ℝ) : positivePDF a H =ᵐ[volume] gammaPDF a H := by
  have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hae] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · rw [positivePDF, ite_eq_right (not_lt.mpr h.le), gammaPDF_of_neg h]
  · rw [positivePDF, ite_eq_left h, gammaPDF_of_nonneg h.le, gammaTerm]

private theorem positivePDF_mass {a H : ℝ} (ha : 0 < a) (hH : 0 < H) :
    ∫⁻ x, positivePDF a H x = 1 := by
  rw [lintegral_congr_ae (positivePDF_ae a H)]
  exact lintegral_gammaPDF_eq_one ha hH

private noncomputable def besselTerm (a z : ℝ) (k : ℕ) : ℝ :=
  z ^ (2 * (k : ℝ) + a - 1) / ((k.factorial : ℝ) * Real.Gamma (k + a))

private theorem besselTerm_pos {a z : ℝ} (ha : 0 < a) (hz : 0 < z) (k : ℕ) :
    0 < besselTerm a z k :=
  div_pos (Real.rpow_pos_of_pos hz _) (mul_pos (by exact_mod_cast k.factorial_pos)
    (Real.Gamma_pos_of_pos (by simpa only [add_comm] using shape_pos ha k)))

private theorem besselTerm_succ {a z : ℝ} (ha : 0 < a) (hz : 0 < z) (k : ℕ) :
    besselTerm a z (k + 1) = z ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + a)) * besselTerm a z k := by
  have hb : 0 < (k : ℝ) + a := by simpa only [add_comm] using shape_pos ha k
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
  simp only [besselTerm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rw [show (k : ℝ) + 1 + a = ((k : ℝ) + a) + 1 by ring, Real.Gamma_add_one hb.ne',
    show 2 * ((k : ℝ) + 1) + a - 1 = (2 * (k : ℝ) + a - 1) + (2 : ℝ) by ring,
    Real.rpow_add hz, Real.rpow_two]
  field_simp [hb.ne', hk, (Real.Gamma_pos_of_pos hb).ne']

private theorem summable_besselTerm {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    Summable (besselTerm a z) := by
  refine summable_of_ratio_norm_eventually_le (r := (1 : ℝ) / 2) (by norm_num) ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * z ^ 2 + 1)
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ (k : ℝ) := by linarith [sq_nonneg z]
  have hden : 0 < ((k : ℝ) + 1) * ((k : ℝ) + a) := by positivity
  rw [Real.norm_of_nonneg (besselTerm_pos ha hz _).le,
    Real.norm_of_nonneg (besselTerm_pos ha hz _).le, besselTerm_succ ha hz]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hden).2 ?_) (besselTerm_pos ha hz _).le
  have hmul : (k : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + a) :=
    le_mul_of_one_le_left (by positivity) (by linarith) |>.trans' (by linarith)
  linarith

private theorem ratio_base_pow {x y c a : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (k : ℕ) :
    (x / y) ^ ((a - 1) / 2) * (√(x * y) / c) ^ (2 * (k : ℝ) + a - 1) =
      x ^ (a + k - 1) * y ^ k / (c ^ (a + k) * c ^ k / c) := by
  rw [Real.div_rpow hx.le hy.le, Real.div_rpow (Real.sqrt_nonneg _) hc.le,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg hx.le hy.le),
    Real.mul_rpow hx.le hy.le]
  have he : (1 / 2 : ℝ) * (2 * (k : ℝ) + a - 1) = (a - 1) / 2 + (k : ℝ) := by ring
  rw [he, Real.rpow_add hx, Real.rpow_add hy, Real.rpow_natCast x, Real.rpow_natCast y,
    show a + (k : ℝ) - 1 = (a - 1) / 2 + (a - 1) / 2 + (k : ℝ) by ring,
    Real.rpow_add hx, Real.rpow_add hx,
    show 2 * (k : ℝ) + a - 1 = (a + k) + (k : ℝ) - 1 by ring,
    Real.rpow_sub hc, Real.rpow_add hc, Real.rpow_one, Real.rpow_natCast c, Real.rpow_natCast x]
  field_simp [(Real.rpow_pos_of_pos hy _).ne', hc.ne']

private theorem term_factorization {a p q r m u : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) (hr1 : r < 1) (hm : 0 < m) (hu : 0 < u) (k : ℕ) :
    (p * q) ^ a / ((1 - r) * Real.Gamma a) *
      (m * u / (r * p * q)) ^ ((a - 1) / 2) * Real.exp (-(p * m + q * u) / (1 - r)) *
      besselTerm a (√(r * p * q * m * u) / (1 - r)) k =
    weight a r k * gammaTerm (a + k) (p / (1 - r)) m * gammaTerm (a + k) (q / (1 - r)) u := by
  have hc : 0 < 1 - r := sub_pos.mpr hr1
  have hG := (Real.Gamma_pos_of_pos ha).ne'
  have hGk := (Real.Gamma_pos_of_pos (shape_pos ha k)).ne'
  have hfk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hcPow (s : ℝ) : (1 - r) ^ s ≠ 0 := (Real.rpow_pos_of_pos hc s).ne'
  have hP : 0 < p * q := mul_pos hp hq
  have hR : 0 < r * p * q := by positivity
  have hW : 0 < m * u := mul_pos hm hu
  have he : Real.exp (-(p * m + q * u) / (1 - r)) =
      Real.exp (-((p / (1 - r)) * m)) * Real.exp (-((q / (1 - r)) * u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hs : r * p * q * m * u = (m * u) * (r * p * q) := by ring
  rw [besselTerm, hs, he, weight, gammaTerm, gammaTerm]
  have hbase := ratio_base_pow hW hR hc (a := a) k
  rw [show (k : ℝ) + a = a + (k : ℝ) by ring]
  -- Isolate the two Bessel powers before clearing the gamma and rate factors.
  rw [show ∀ A B C D E : ℝ, A * B * C * (D / E) = A * (B * D) * C / E by
    intros; ring, hbase]
  rw [Real.div_rpow hp.le hc.le, Real.div_rpow hq.le hc.le,
    Real.mul_rpow hm.le hu.le, Real.mul_rpow hp.le hq.le,
    mul_pow, mul_pow, Real.rpow_add hp, Real.rpow_add hq, Real.rpow_add hc,
    Real.rpow_natCast p, Real.rpow_natCast q, Real.rpow_natCast (1 - r)]
  field_simp [hG, hGk, hfk, hc.ne', hcPow a, hcPow (a + k)]

private theorem joint_expansion {a p q r : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hr1 : r < 1) (x : ℝ × ℝ) : jointPDF a p q r x =
    ∑' k : ℕ, ENNReal.ofReal (weight a r k) *
      (positivePDF (a + k) (p / (1 - r)) x.1 * positivePDF (a + k) (q / (1 - r)) x.2) := by
  by_cases hx : 0 < x.1 ∧ 0 < x.2
  · have hc : 0 < 1 - r := sub_pos.mpr hr1
    let z := √(r * p * q * x.1 * x.2) / (1 - r)
    have hz : 0 < z := div_pos (Real.sqrt_pos.2 (by positivity [hx.1, hx.2])) hc
    let C := (p * q) ^ a / ((1 - r) * Real.Gamma a) *
      (x.1 * x.2 / (r * p * q)) ^ ((a - 1) / 2) * Real.exp (-(p * x.1 + q * x.2) / (1 - r))
    have hC : 0 ≤ C := by dsimp only [C]; positivity [Real.Gamma_pos_of_pos ha, hx.1, hx.2]
    have hsum := (summable_besselTerm ha hz).mul_left C
    rw [jointPDF, ite_eq_left hx]
    change ENNReal.ofReal (C * ∑' k : ℕ, besselTerm a z k) = _
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg hC (besselTerm_pos ha hz k).le) hsum]
    congr 1
    funext k
    have hw := weight_nonneg ha hr.le hr1 k
    have hm : 0 ≤ gammaTerm (a + k) (p / (1 - r)) x.1 := by
      unfold gammaTerm
      positivity [Real.Gamma_pos_of_pos (shape_pos ha k), hx.1]
    rw [term_factorization ha hp hq hr hr1 hx.1 hx.2, positivePDF, positivePDF,
      ite_eq_left hx.1, ite_eq_left hx.2, ENNReal.ofReal_mul (mul_nonneg hw hm),
      ENNReal.ofReal_mul hw, mul_assoc]
  · rw [jointPDF, ite_eq_right hx]
    push Not at hx
    by_cases h₁ : 0 < x.1
    · simp [positivePDF, h₁, not_lt.mpr (hx h₁)]
    · simp [positivePDF, h₁]

private theorem measurable_joint {a p q r : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hr1 : r < 1) : Measurable (jointPDF a p q r) := by
  rw [show jointPDF a p q r = _ from funext (joint_expansion ha hp hq hr hr1)]
  exact Measurable.tsum fun _ => measurable_const.mul
    (((measurable_positivePDF _ _).comp measurable_fst).mul
      ((measurable_positivePDF _ _).comp measurable_snd))

section Marginals

private noncomputable abbrev Joint (a p q r : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (jointPDF a p q r)

private theorem measurable_mixtureTerm {a H : ℝ} (r : ℝ) (k : ℕ) :
    Measurable (fun x => ENNReal.ofReal (weight a r k) * positivePDF (a + k) H x) :=
  measurable_const.mul (measurable_positivePDF _ _)

private theorem eq_gamma_mixture_term {a p r : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hr1 : r < 1) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    weight a r k * gammaTerm (a + k) (p / (1 - r)) x =
      (1 - r) ^ a * gammaTerm a (p / (1 - r)) x *
        ((r * (p / (1 - r)) * x) ^ k / (k.factorial : ℝ)) := by
  have h := div_pos hp (sub_pos.mpr hr1)
  have hG := (Real.Gamma_pos_of_pos ha).ne'
  have hGk := (Real.Gamma_pos_of_pos (shape_pos ha k)).ne'
  have hfk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [weight, gammaTerm, gammaTerm, Real.rpow_add h, Real.rpow_natCast,
    show a + (k : ℝ) - 1 = a - 1 + (k : ℝ) by ring, Real.rpow_add hx, Real.rpow_natCast,
    mul_pow, mul_pow]
  field_simp [hG, hGk, hfk]

private theorem gamma_mixture {a p r : ℝ} (ha : 0 < a) (hp : 0 < p) (hr : 0 ≤ r)
    (hr1 : r < 1) (x : ℝ) :
    (∑' k, ENNReal.ofReal (weight a r k) * positivePDF (a + k) (p / (1 - r)) x) =
      positivePDF a p x := by
  by_cases hx : 0 < x
  · let H := p / (1 - r)
    let C := (1 - r) ^ a * gammaTerm a H x
    have hH : 0 < H := div_pos hp (sub_pos.mpr hr1)
    have hC : 0 ≤ C := by dsimp [C, gammaTerm]; positivity [Real.Gamma_pos_of_pos ha]
    have hw (k : ℕ) : 0 ≤ (r * H * x) ^ k / (k.factorial : ℝ) := by positivity
    have hs : HasSum (fun k : ℕ => (r * H * x) ^ k / (k.factorial : ℝ))
        (Real.exp (r * H * x)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    have ht : ∀ k : ℕ, ENNReal.ofReal (weight a r k) * positivePDF (a + k) H x =
        ENNReal.ofReal (C * ((r * H * x) ^ k / (k.factorial : ℝ))) := by
      intro k
      rw [positivePDF, ite_eq_left hx, ← ENNReal.ofReal_mul (weight_nonneg ha hr hr1 k),
        eq_gamma_mixture_term ha hp hr1 k hx]
    change (∑' k, ENNReal.ofReal (weight a r k) * positivePDF (a + k) H x) = positivePDF a p x
    simp only [ht]
    rw [positivePDF, ite_eq_left hx, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg hC (hw k)) (hs.summable.mul_left C), (hs.mul_left C).tsum_eq]
    congr 1
    have hCpow : (1 - r) ^ a * H ^ a = p ^ a := by
      rw [← Real.mul_rpow (sub_pos.mpr hr1).le hH.le]
      dsimp [H]
      rw [mul_div_cancel₀ _ (sub_pos.mpr hr1).ne']
    have he : -(H * x) + r * H * x = -(p * x) := by
      dsimp [H]
      field_simp [(sub_pos.mpr hr1).ne']
      ring
    change (1 - r) ^ a * (H ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(H * x))) *
      Real.exp (r * H * x) = gammaTerm a p x
    rw [gammaTerm, show ∀ A B G X E F : ℝ, A * (B / G * X * E) * F =
      (A * B) / G * X * (E * F) by intros; ring, hCpow, ← Real.exp_add, he]
  · simp [positivePDF, hx]

private theorem joint_test_prod {a p q r : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hr1 : r < 1) {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z, f z.1 * g z.2 ∂Joint a p q r) = ∑' k, ENNReal.ofReal (weight a r k) *
      ((∫⁻ x, positivePDF (a + k) (p / (1 - r)) x * f x) *
       (∫⁻ y, positivePDF (a + k) (q / (1 - r)) y * g y)) := by
  have hfg : Measurable (fun z : ℝ × ℝ => f z.1 * g z.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  unfold Joint
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_joint ha hp hq hr hr1) hfg]
  simp only [Pi.mul_apply, joint_expansion ha hp hq hr hr1, ← ENNReal.tsum_mul_right]
  rw [lintegral_tsum]
  · congr 1
    funext k
    simp_rw [show ∀ w a b c d : ℝ≥0∞, (w * (a * b)) * (c * d) = w * ((a * c) * (b * d)) by
      intros; ac_rfl]
    let u (x : ℝ) := positivePDF (a + k) (p / (1 - r)) x * f x
    let v (y : ℝ) := positivePDF (a + k) (q / (1 - r)) y * g y
    have hu : Measurable u := (measurable_positivePDF _ _).mul hf
    have hv : Measurable v := (measurable_positivePDF _ _).mul hg
    have huv : Measurable (fun z : ℝ × ℝ => u z.1 * v z.2) :=
      (hu.comp measurable_fst).mul (hv.comp measurable_snd)
    change (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (weight a r k) * (u z.1 * v z.2)) = _
    rw [lintegral_const_mul _ huv, Measure.volume_eq_prod,
      lintegral_prod_mul hu.aemeasurable hv.aemeasurable]
  · intro k
    exact ((measurable_const.mul (((measurable_positivePDF _ _).comp measurable_fst).mul
      ((measurable_positivePDF _ _).comp measurable_snd))).mul hfg).aemeasurable

private theorem gamma_mixture_test {a p r : ℝ} (ha : 0 < a) (hp : 0 < p) (hr : 0 ≤ r)
    (hr1 : r < 1) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∑' k, ENNReal.ofReal (weight a r k) * ∫⁻ x, positivePDF (a + k) (p / (1 - r)) x * f x) =
      ∫⁻ x, f x ∂gammaMeasure a p := by
  have h (k : ℕ) : ENNReal.ofReal (weight a r k) *
      (∫⁻ x, positivePDF (a + k) (p / (1 - r)) x * f x) =
      ∫⁻ x, (ENNReal.ofReal (weight a r k) * positivePDF (a + k) (p / (1 - r)) x) * f x := by
    simp_rw [mul_assoc]
    exact (lintegral_const_mul _ (show Measurable (fun x =>
      positivePDF (a + k) (p / (1 - r)) x * f x) from (measurable_positivePDF _ _).mul hf)).symm
  simp_rw [h]
  have hm (k : ℕ) : Measurable (fun x =>
      (ENNReal.ofReal (weight a r k) * positivePDF (a + k) (p / (1 - r)) x) * f x) :=
    (measurable_mixtureTerm (a := a) (H := p / (1 - r)) r k).mul hf
  rw [← lintegral_tsum (fun k => (hm k).aemeasurable)]
  simp only [ENNReal.tsum_mul_right, gamma_mixture ha hp hr hr1]
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDF a p) hf]
  exact lintegral_congr_ae <| (positivePDF_ae a p).mono fun x hx => by
    simp only [Pi.mul_apply, hx]

private theorem marginal_fst {a p q r : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hr1 : r < 1) : (Joint a p q r).map Prod.fst = gammaMeasure a p := by
  ext s hs
  let f := s.indicator (fun _ : ℝ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hs
  have h := joint_test_prod ha hp hq hr hr1 hf (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [mul_one, positivePDF_mass (shape_pos ha _) (div_pos hq (sub_pos.mpr hr1))] at h
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  change (∫⁻ x, f x ∂(Joint a p q r).map Prod.fst) = ∫⁻ x, f x ∂gammaMeasure a p
  rw [lintegral_map hf measurable_fst]
  exact h.trans (gamma_mixture_test ha hp hr.le hr1 hf)

private theorem marginal_snd {a p q r : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hr1 : r < 1) : (Joint a p q r).map Prod.snd = gammaMeasure a q := by
  ext s hs
  let f := s.indicator (fun _ : ℝ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hs
  have h := joint_test_prod ha hp hq hr hr1 (measurable_const (a := (1 : ℝ≥0∞))) hf
  simp only [one_mul, mul_one,
    positivePDF_mass (shape_pos ha _) (div_pos hp (sub_pos.mpr hr1))] at h
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  change (∫⁻ x, f x ∂(Joint a p q r).map Prod.snd) = ∫⁻ x, f x ∂gammaMeasure a q
  rw [lintegral_map hf measurable_snd]
  exact h.trans (gamma_mixture_test ha hq hr.le hr1 hf)

private theorem ae_pos_joint (a p q r : ℝ) : ∀ᵐ z ∂Joint a p q r, 0 < z.1 ∧ 0 < z.2 := by
  have hS : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} :=
    (measurable_fst measurableSet_Ioi).inter (measurable_snd measurableSet_Ioi)
  rw [ae_iff]
  change volume.withDensity (jointPDF a p q r) ({z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2}ᶜ) = 0
  rw [withDensity_apply _ hS.compl]
  have h (z : ℝ × ℝ) (hz : z ∈ {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2}ᶜ) :
      jointPDF a p q r z = 0 := by
    rw [jointPDF, ite_eq_right (show ¬ (0 < z.1 ∧ 0 < z.2) from hz)]
  rw [setLIntegral_congr_fun (g := fun _ => 0) hS.compl h, lintegral_zero]

end Marginals

section Moments

private theorem positivePDF_mean {a H : ℝ} (ha : 0 < a) (hH : 0 < H) :
    (∫⁻ x, positivePDF a H x * ENNReal.ofReal x) = ENNReal.ofReal (a / H) := by
  have h := lintegral_gammaPDF_mul_rpow (a := a) (b := 1) (r := H) ha (by linarith) hH
  simp only [Real.rpow_one, Real.Gamma_add_one ha.ne'] at h
  rw [mul_comm (Real.Gamma a) H, mul_div_mul_right _ _ (Real.Gamma_pos_of_pos ha).ne'] at h
  exact (lintegral_congr_ae <| (positivePDF_ae a H).mono fun x hx => by rw [hx]).trans h

private theorem weight_shifted_sq {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => (a + k) ^ 2 * weight a r k) ((a ^ 2 + a * r) / (1 - r) ^ 2) := by
  let m := a * r / (1 - r)
  have hm : 0 ≤ m := div_nonneg (mul_nonneg ha.le hr) (sub_pos.mpr hr1).le
  have h₀ := (hasSum_weight ha hr hr1).mul_left (a ^ 2)
  have h₁ : HasSum (fun k : ℕ => (k : ℝ) * weight a r k) m := by
    simpa only [weight_eq_nb ha hr hr1, m] using hasSum_mul_negBinomialReal ha hm
  have h₂ : HasSum (fun k : ℕ => (k : ℝ) ^ 2 * weight a r k) (m + m ^ 2 / a + m ^ 2) := by
    simpa only [weight_eq_nb ha hr hr1, m] using hasSum_sq_negBinomialReal ha hm
  have hs := (h₀.add ((h₁.mul_left (2 * a)).add h₂)).congr_fun
    (g := fun k : ℕ => (a + k) ^ 2 * weight a r k) (fun k => by ring)
  convert hs using 1
  · dsimp only [m]
    field_simp [ha.ne', (sub_pos.mpr hr1).ne']
    ring

private theorem joint_cross_moment {a p q r : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hr1 : r < 1) :
    (∫⁻ z, ENNReal.ofReal (z.1 * z.2) ∂Joint a p q r) =
      ENNReal.ofReal ((a ^ 2 + a * r) / (p * q)) := by
  have hc : 0 < 1 - r := sub_pos.mpr hr1
  have hA : (∫⁻ z, ENNReal.ofReal (z.1 * z.2) ∂Joint a p q r) =
      ∫⁻ z, ENNReal.ofReal z.1 * ENNReal.ofReal z.2 ∂Joint a p q r := by
    apply lintegral_congr_ae
    filter_upwards [ae_pos_joint a p q r] with z hz
    exact ENNReal.ofReal_mul hz.1.le
  rw [hA, joint_test_prod ha hp hq hr hr1 (by fun_prop) (by fun_prop)]
  simp only [positivePDF_mean (shape_pos ha _) (div_pos hp hc),
    positivePDF_mean (shape_pos ha _) (div_pos hq hc)]
  let C := (1 - r) ^ 2 / (p * q)
  have H (k : ℕ) : ENNReal.ofReal (weight a r k) *
      (ENNReal.ofReal ((a + k) / (p / (1 - r))) * ENNReal.ofReal ((a + k) / (q / (1 - r)))) =
      ENNReal.ofReal (C * ((a + k) ^ 2 * weight a r k)) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (a + (k : ℝ)) / (p / (1 - r))),
      ← ENNReal.ofReal_mul (weight_nonneg ha hr.le hr1 k)]
    congr 1
    dsimp only [C]
    field_simp [hp.ne', hq.ne', hc.ne']
  simp_rw [H]
  have hsum := (weight_shifted_sq ha hr.le hr1).mul_left C
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by dsimp [C]; positivity)
    (mul_nonneg (sq_nonneg _) (weight_nonneg ha hr.le hr1 k))) hsum.summable, hsum.tsum_eq]
  congr 1
  dsimp only [C]
  field_simp [hp.ne', hq.ne', hc.ne']

private theorem crossing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M U : Ω → ℝ} {a p q r : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hr1 : r < 1) (hMU : HasLaw (fun ω => (M ω, U ω)) (Joint a p q r) P)
    (hM : HasLaw M (gammaMeasure a p) P) (hU : HasLaw U (gammaMeasure a q) P)
    (hn : ∀ᵐ ω ∂P, 0 < M ω ∧ 0 < U ω) :
    covariance M U P / Real.sqrt (variance M P * variance U P) = r := by
  have hMl := hM.memLp (memLp_id_gammaMeasure ha hp)
  have hUl := hU.memLp (memLp_id_gammaMeasure ha hq)
  have hprod : Integrable (fun ω => M ω * U ω) P := hMl.integrable_mul hUl
  have hn' : 0 ≤ᵐ[P] (fun ω => M ω * U ω) := hn.mono fun _ h => (mul_pos h.1 h.2).le
  have hMo : (∫ ω, M ω ∂P) = a / p := hM.integral_eq.trans (integral_id_gammaMeasure ha hp)
  have hUo : (∫ ω, U ω ∂P) = a / q := hU.integral_eq.trans (integral_id_gammaMeasure ha hq)
  have hProd : (∫ ω, M ω * U ω ∂P) = (a ^ 2 + a * r) / (p * q) := by
    apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hn') (by positivity)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hprod hn']
    exact (hMU.lintegral_comp (f := fun z => ENNReal.ofReal (z.1 * z.2)) (by fun_prop)).trans
      (joint_cross_moment ha hp hq hr hr1)
  have hV₁ := hM.variance_eq.trans (variance_id_gammaMeasure ha hp)
  have hV₂ := hU.variance_eq.trans (variance_id_gammaMeasure ha hq)
  rw [covariance_eq_sub hMl hUl]
  change ((∫ ω, M ω * U ω ∂P) - (∫ ω, M ω ∂P) * (∫ ω, U ω ∂P)) / _ = r
  rw [hProd, hMo, hUo, hV₁, hV₂]
  have he : a / p ^ 2 * (a / q ^ 2) = (a / (p * q)) ^ 2 := by ring
  rw [he, Real.sqrt_sq (div_pos ha (mul_pos hp hq)).le]
  field_simp [ha.ne', hp.ne', hq.ne']
  ring

end Moments

section RatioCoordinates

private noncomputable def ratio (z : ℝ × ℝ) : ℝ := z.1 / (z.1 + z.2)

private theorem measurable_ratio : Measurable ratio := by unfold ratio; fun_prop

private noncomputable def radial (a p q r b s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal s * jointPDF a p q r (s * b, s * (1 - b))

private theorem measurable_radial {a p q r : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hr1 : r < 1) :
    Measurable (fun z : ℝ × ℝ => radial a p q r z.1 z.2) := by
  unfold radial
  exact measurable_snd.ennreal_ofReal.mul ((measurable_joint ha hp hq hr hr1).comp (by fun_prop))

private theorem integrate_ratio {a p q r : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hr1 : r < 1) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f (ratio z) ∂Joint a p q r) = ∫⁻ b, (∫⁻ s, radial a p q r b s) * f b := by
  let F (m s : ℝ) := jointPDF a p q r (m, s - m) * f (m / s)
  have hpdf := measurable_joint ha hp hq hr hr1
  have hF : Measurable (Function.uncurry F) := by
    exact (hpdf.comp (show Measurable (fun z : ℝ × ℝ => (z.1, z.2 - z.1)) by fun_prop)).mul
      (hf.comp (show Measurable (fun z : ℝ × ℝ => z.1 / z.2) by fun_prop))
  have hfr : Measurable (fun z => f (ratio z)) := hf.comp measurable_ratio
  unfold Joint
  rw [lintegral_withDensity_eq_lintegral_mul _ hpdf hfr, Measure.volume_eq_prod,
    lintegral_prod _ (hpdf.mul hfr).aemeasurable]
  have hshift (m : ℝ) : (∫⁻ u, jointPDF a p q r (m, u) * f (ratio (m, u))) = ∫⁻ s, F m s := by
    calc
      _ = ∫⁻ u, F m (m + u) := by simp only [F, ratio, add_sub_cancel_left]
      _ = _ := lintegral_add_left_eq_self (F m) m
  simp only [Pi.mul_apply, hshift]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have hscale (s : ℝ) : (∫⁻ m, F m s) = ∫⁻ b, radial a p q r b s * f b := by
    by_cases hs : 0 < s
    · rw [lintegral_comp_mul_left_of_pos hs (fun m => F m s)]
      have he (b : ℝ) : F (s * b) s = jointPDF a p q r (s * b, s * (1 - b)) * f b := by
        dsimp only [F]
        rw [show s * (1 - b) = s - s * b by ring, mul_div_cancel_left₀ b hs.ne']
      simp_rw [he]
      rw [← lintegral_const_mul (ENNReal.ofReal s) (show Measurable (fun b =>
        jointPDF a p q r (s * b, s * (1 - b)) * f b) from (hpdf.comp (by fun_prop)).mul hf)]
      simp only [radial, mul_assoc]
    · have hzero (m : ℝ) : F m s = 0 := by
        dsimp only [F]
        rw [jointPDF, ite_eq_right, zero_mul]
        intro hm
        exact hs (by linarith [hm.1, hm.2])
      simp only [hzero, lintegral_zero, radial, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hs),
        zero_mul]
  simp_rw [hscale]
  have hmr : Measurable (Function.uncurry (fun s b => radial a p q r b s * f b)) :=
    ((measurable_radial ha hp hq hr hr1).comp measurable_swap).mul (hf.comp measurable_snd)
  rw [lintegral_lintegral_swap hmr.aemeasurable]
  apply lintegral_congr
  intro b
  have hm : Measurable (fun s => radial a p q r b s) :=
    (measurable_radial ha hp hq hr hr1).comp (show Measurable (fun s : ℝ => (b, s)) by fun_prop)
  simp_rw [mul_comm _ (f b)]
  rw [lintegral_const_mul _ hm]

end RatioCoordinates

section RatioSeries

private noncomputable def linearRate (p q b : ℝ) : ℝ := p * b + q * (1 - b)

private theorem linearRate_pos {p q b : ℝ} (hp : 0 < p) (hq : 0 < q) (hb : b ∈ Ioo 0 1) :
    0 < linearRate p q b := add_pos (mul_pos hp hb.1) (mul_pos hq (sub_pos.mpr hb.2))

private noncomputable def ratioTerm (a p q b : ℝ) : ℝ :=
  (p * q) ^ a / Real.Gamma a ^ 2 * (b * (1 - b)) ^ (a - 1) *
    (Real.Gamma (2 * a) / linearRate p q b ^ (2 * a))

private theorem ratioTerm_scale {a p q b c : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : 0 < c)
    (hb : b ∈ Ioo 0 1) : ratioTerm a (p / c) (q / c) b = ratioTerm a p q b := by
  have hL := linearRate_pos hp hq hb
  have hl : linearRate (p / c) (q / c) b = linearRate p q b / c := by unfold linearRate; ring
  have hpp : (p / c) * (q / c) = p * q / c ^ 2 := by ring
  have hcP : c ^ (2 * a) = (c ^ 2) ^ a := by
    rw [← Real.rpow_two c, ← Real.rpow_mul hc.le]
  rw [ratioTerm, ratioTerm, hl, hpp, Real.div_rpow (mul_pos hp hq).le (sq_nonneg c),
    Real.div_rpow hL.le hc.le, hcP]
  have hcp : (c ^ 2) ^ a ≠ 0 := (Real.rpow_pos_of_pos (sq_pos_of_pos hc) _).ne'
  field_simp [hcp]

private theorem radialTerm_integral {a p q b : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hb : b ∈ Ioo 0 1) : (∫⁻ s, ENNReal.ofReal s *
      (positivePDF a p (s * b) * positivePDF a q (s * (1 - b)))) =
      ENNReal.ofReal (ratioTerm a p q b) := by
  let C := (p * q) ^ a / Real.Gamma a ^ 2 * (b * (1 - b)) ^ (a - 1)
  let L := linearRate p q b
  let g (s : ℝ) := ENNReal.ofReal (if 0 < s then s ^ (2 * a - 1) * Real.exp (-(L * s)) else 0)
  have hL : 0 < L := linearRate_pos hp hq hb
  have hb' := sub_pos.mpr hb.2
  have hC : 0 ≤ C := by dsimp [C]; positivity [hb.1]
  have hg : Measurable g := by
    dsimp [g]
    exact (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).ennreal_ofReal
  have he (s : ℝ) : ENNReal.ofReal s *
      (positivePDF a p (s * b) * positivePDF a q (s * (1 - b))) = ENNReal.ofReal C * g s := by
    by_cases hs : 0 < s
    · have hp₁ : 0 ≤ gammaTerm a p (s * b) := by
        unfold gammaTerm
        positivity [Real.Gamma_pos_of_pos ha, hb.1]
      rw [positivePDF, positivePDF, ite_eq_left (mul_pos hs hb.1), ite_eq_left (mul_pos hs hb'),
        ← ENNReal.ofReal_mul hp₁, ← ENNReal.ofReal_mul hs.le]
      dsimp only [g]
      rw [ite_eq_left hs, ← ENNReal.ofReal_mul hC]
      congr 1
      have hexp : -(p * (s * b)) + -(q * (s * (1 - b))) = -(L * s) := by
        dsimp [L, linearRate]; ring
      have hpw : s * (s ^ (a - 1) * s ^ (a - 1)) = s ^ (2 * a - 1) := by
        calc
          _ = s ^ (1 : ℝ) * (s ^ (a - 1) * s ^ (a - 1)) := by rw [Real.rpow_one]
          _ = _ := by
            rw [← Real.rpow_add hs, ← Real.rpow_add hs]
            congr 1
            ring
      rw [gammaTerm, gammaTerm, Real.mul_rpow hs.le hb.1.le, Real.mul_rpow hs.le hb'.le]
      calc
        _ = (p ^ a * q ^ a) / Real.Gamma a ^ 2 *
            (b ^ (a - 1) * (1 - b) ^ (a - 1)) *
            (s * (s ^ (a - 1) * s ^ (a - 1))) *
            (Real.exp (-(p * (s * b))) * Real.exp (-(q * (s * (1 - b))))) := by ring
        _ = _ := by
          rw [← Real.mul_rpow hp.le hq.le, ← Real.mul_rpow hb.1.le hb'.le, hpw,
            ← Real.exp_add, hexp]
          exact mul_assoc _ _ _
    · simp [g, hs, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hs)]
  simp only [he]
  rw [lintegral_const_mul _ hg]
  have hi : (∫⁻ s, g s) = ENNReal.ofReal (Real.Gamma (2 * a) / L ^ (2 * a)) :=
    lintegral_rpow_mul_exp_neg_mul_Ioi (by linarith) hL
  rw [hi, ← ENNReal.ofReal_mul hC]
  rfl

private theorem gamma_pair_ratio {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Real.Gamma (2 * (a + k)) / Real.Gamma (a + k) =
      Real.Gamma (2 * a) / Real.Gamma a * (4 : ℝ) ^ k *
        (Real.Gamma (a + 1 / 2 + k) / Real.Gamma (a + 1 / 2)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, pow_zero, mul_one,
      div_self (Real.Gamma_pos_of_pos (by linarith : 0 < a + 1 / 2)).ne']
  | succ k ih =>
    have h := shape_pos ha k
    have hhalf : 0 < a + 1 / 2 + (k : ℝ) := by linarith
    have hh : 0 < 2 * (a + (k : ℝ)) := by linarith
    simp only [Nat.cast_succ, pow_succ]
    simp only [← add_assoc, Real.Gamma_add_one h.ne', Real.Gamma_add_one hhalf.ne']
    rw [show 2 * (a + (k : ℝ) + 1) = (2 * (a + k) + 1) + 1 by ring,
      Real.Gamma_add_one (by positivity : 2 * (a + (k : ℝ)) + 1 ≠ 0),
      Real.Gamma_add_one hh.ne']
    have hstep : (2 * (a + (k : ℝ)) + 1) * (2 * (a + k) * Real.Gamma (2 * (a + k))) /
        ((a + k) * Real.Gamma (a + k)) =
      (4 * (a + 1 / 2 + k)) * (Real.Gamma (2 * (a + k)) / Real.Gamma (a + k)) := by
      field_simp [h.ne', (Real.Gamma_pos_of_pos h).ne']
      ring
    rw [hstep, ih]
    ring

private noncomputable def ratioMix (p q r b : ℝ) : ℝ :=
  4 * r * p * q * (b * (1 - b)) / linearRate p q b ^ 2

private theorem ratioMix_bounds {p q r b : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 ≤ r)
    (hr1 : r < 1) (hb : b ∈ Ioo 0 1) : ratioMix p q r b ∈ Ico 0 1 := by
  have hx : 0 < p * b := mul_pos hp hb.1
  have hy : 0 < q * (1 - b) := mul_pos hq (sub_pos.mpr hb.2)
  have hL := linearRate_pos hp hq hb
  refine ⟨by unfold ratioMix; positivity [hb.1, sub_pos.mpr hb.2], ?_⟩
  have he : 4 * r * p * q * (b * (1 - b)) = r * (4 * (p * b) * (q * (1 - b))) := by ring
  rw [ratioMix, div_lt_one (sq_pos_of_pos hL), he]
  exact (mul_lt_of_lt_one_left (by positivity) hr1).trans_le (by
    unfold linearRate
    nlinarith [sq_nonneg (p * b - q * (1 - b))])

private noncomputable def ratioConstant (a p q r b : ℝ) : ℝ :=
  Real.Gamma (2 * a) / Real.Gamma a ^ 2 * (p * q) ^ a * (1 - r) ^ a *
    (b * (1 - b)) ^ (a - 1) / linearRate p q b ^ (2 * a)

private theorem mixture_term_closed {a p q r b : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 ≤ r) (hr1 : r < 1) (hb : b ∈ Ioo 0 1) (k : ℕ) :
    weight a r k * ratioTerm (a + k) p q b =
      ratioConstant a p q r b / (1 - ratioMix p q r b) ^ (a + 1 / 2) *
        weight (a + 1 / 2) (ratioMix p q r b) k := by
  let L := linearRate p q b
  let w := b * (1 - b)
  let x := ratioMix p q r b
  have hL : 0 < L := linearRate_pos hp hq hb
  have hw : 0 < w := mul_pos hb.1 (sub_pos.mpr hb.2)
  have hP := mul_pos hp hq
  have hx : 0 < 1 - x := sub_pos.mpr (ratioMix_bounds hp hq hr hr1 hb).2
  have hGk := (Real.Gamma_pos_of_pos (shape_pos ha k)).ne'
  have hG := (Real.Gamma_pos_of_pos ha).ne'
  have he : L ^ (2 * (a + (k : ℝ))) = L ^ (2 * a) * (L ^ 2) ^ k := by
    rw [show 2 * (a + (k : ℝ)) = 2 * a + (2 : ℝ) * (k : ℝ) by ring,
      Real.rpow_add hL, Real.rpow_mul hL.le (2 : ℝ) (k : ℝ), Real.rpow_two, Real.rpow_natCast]
  have hfk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hgHalf : Real.Gamma (a + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hLpow : L ^ (2 * a) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  have hpow := (Real.rpow_pos_of_pos hx (a + 1 / 2)).ne'
  have hA : weight a r k * ratioTerm (a + k) p q b =
      (Real.Gamma (2 * (a + k)) / Real.Gamma (a + k)) *
        ((p * q) ^ (a + k) * (1 - r) ^ a * w ^ (a + k - 1) * r ^ k /
          ((k.factorial : ℝ) * Real.Gamma a * L ^ (2 * (a + k)))) := by
    unfold weight ratioTerm
    dsimp only [w, L]
    field_simp [hGk]
  rw [hA, gamma_pair_ratio ha, he, Real.rpow_add hP, Real.rpow_natCast,
    show a + (k : ℝ) - 1 = a - 1 + (k : ℝ) by ring, Real.rpow_add hw, Real.rpow_natCast]
  unfold ratioConstant weight
  change _ = (Real.Gamma (2 * a) / Real.Gamma a ^ 2 * (p * q) ^ a * (1 - r) ^ a *
    w ^ (a - 1) / L ^ (2 * a)) / (1 - x) ^ (a + 1 / 2) *
      (Real.Gamma (a + 1 / 2 + k) / ((k.factorial : ℝ) * Real.Gamma (a + 1 / 2)) *
        (1 - x) ^ (a + 1 / 2) * x ^ k)
  have hxpow : x ^ k = (4 : ℝ) ^ k * r ^ k * (p * q) ^ k * w ^ k / (L ^ 2) ^ k := by
    dsimp [x, ratioMix, L, w]
    simp only [div_pow, mul_pow]
    ring
  rw [hxpow]
  field_simp [hG, hfk, hgHalf, hLpow, hpow, pow_ne_zero _ hL.ne']

private theorem ratioConstant_eq {a p q r b : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q) (hr : 0 ≤ r)
    (hr1 : r < 1) (hb : b ∈ Ioo 0 1) :
    ratioConstant a p q r b / (1 - ratioMix p q r b) ^ (a + 1 / 2) =
      ratioPDFReal a (p / q) r b := by
  let L := linearRate p q b
  let x := ratioMix p q r b
  have hL : 0 < L := linearRate_pos hp hq hb
  have hx : 0 < 1 - x := sub_pos.mpr (ratioMix_bounds hp hq hr hr1 hb).2
  have he : L ^ 2 - 4 * r * p * q * (b * (1 - b)) = L ^ 2 * (1 - x) := by
    change L ^ 2 - 4 * r * p * q * (b * (1 - b)) =
      L ^ 2 * (1 - 4 * r * p * q * (b * (1 - b)) / L ^ 2)
    field_simp [hL.ne']
  have hpow : (L ^ 2) ^ (a + 1 / 2) = L ^ (2 * a) * L := by
    rw [← Real.rpow_two L, ← Real.rpow_mul hL.le,
      show 2 * (a + 1 / 2) = 2 * a + 1 by ring, Real.rpow_add hL, Real.rpow_one]
  rw [ProbabilityTheory.WicksellKibble.ratioPDFReal_eq_rates hp hq hr1 hb]
  change _ = _ * L / (L ^ 2 - _) ^ (a + 1 / 2)
  rw [he, Real.mul_rpow (sq_nonneg L) hx.le, hpow]
  unfold ratioConstant
  change _ / L ^ (2 * a) / (1 - x) ^ (a + 1 / 2) = _ * L /
      (L ^ (2 * a) * L * (1 - x) ^ (a + 1 / 2))
  field_simp [hL.ne', (Real.Gamma_pos_of_pos ha).ne',
    (Real.rpow_pos_of_pos hL (2 * a)).ne', (Real.rpow_pos_of_pos hx (a + 1 / 2)).ne']

end RatioSeries

section RatioLaw

private theorem radial_mass {a p q r : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hr1 : r < 1) (b : ℝ) :
    (∫⁻ s, radial a p q r b s) = ENNReal.ofReal (ratioPDFReal a (p / q) r b) := by
  by_cases hb : b ∈ Ioo 0 1
  · let P := p / (1 - r)
    let Q := q / (1 - r)
    have hc := sub_pos.mpr hr1
    let R (k : ℕ) (s : ℝ) := ENNReal.ofReal s *
      (positivePDF (a + k) P (s * b) * positivePDF (a + k) Q (s * (1 - b)))
    have hR (k : ℕ) : Measurable (R k) := by
      dsimp only [R]
      exact measurable_id.ennreal_ofReal.mul
        (((measurable_positivePDF _ _).comp (by fun_prop)).mul
          ((measurable_positivePDF _ _).comp (by fun_prop)))
    have hor (s : ℝ) : radial a p q r b s = ∑' k, ENNReal.ofReal (weight a r k) * R k s := by
      rw [radial, joint_expansion ha hp hq hr hr1, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro k
      dsimp only [R, P, Q]
      ac_rfl
    simp only [hor]
    have hmeas (k : ℕ) : Measurable (fun s => ENNReal.ofReal (weight a r k) * R k s) :=
      measurable_const.mul (hR k)
    rw [lintegral_tsum (fun k => (hmeas k).aemeasurable)]
    let x := ratioMix p q r b
    have hx : x ∈ Ico 0 1 := ratioMix_bounds hp hq hr.le hr1 hb
    have ha' : 0 < a + 1 / 2 := by linarith
    let c := ratioPDFReal a (p / q) r b
    have hC : 0 ≤ c :=
      ((ProbabilityTheory.WicksellKibble.ratioPDFReal_pos_iff ha (div_pos hp hq) hr1).2 hb).le
    have hterm (k : ℕ) :
        (∫⁻ s, ENNReal.ofReal (weight a r k) * R k s) =
          ENNReal.ofReal c * ENNReal.ofReal (weight (a + 1 / 2) x k) := by
      rw [lintegral_const_mul _ (hR k)]
      have hRint : (∫⁻ s, R k s) = ENNReal.ofReal (ratioTerm (a + k) P Q b) :=
        radialTerm_integral (shape_pos ha k) (div_pos hp hc) (div_pos hq hc) hb
      rw [hRint, ratioTerm_scale hp hq hc hb, ← ENNReal.ofReal_mul (weight_nonneg ha hr.le hr1 k),
        mixture_term_closed ha hp hq hr.le hr1 hb, ratioConstant_eq ha hp hq hr.le hr1 hb,
        ENNReal.ofReal_mul hC]
    simp only [hterm, ENNReal.tsum_mul_left]
    rw [← ENNReal.ofReal_tsum_of_nonneg (weight_nonneg ha' hx.1 hx.2)
      (hasSum_weight ha' hx.1 hx.2).summable, (hasSum_weight ha' hx.1 hx.2).tsum_eq,
      ENNReal.ofReal_one, mul_one]
  · have hn (s : ℝ) : radial a p q r b s = 0 := by
      by_cases hs : 0 < s
      · have h : ¬ (0 < s * b ∧ 0 < s * (1 - b)) := by
          intro h
          exact hb ⟨(mul_pos_iff_of_pos_left hs).mp h.1,
            sub_pos.mp ((mul_pos_iff_of_pos_left hs).mp h.2)⟩
        simp only [radial, jointPDF, ite_eq_right h, mul_zero]
      · simp only [radial, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hs), zero_mul]
    simp only [hn, lintegral_zero, ratioPDFReal, ite_eq_right (show ¬ (0 < b ∧ b < 1) from hb),
      ENNReal.ofReal_zero]

private theorem ratio_pushforward {a p q r : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hr1 : r < 1) : (Joint a p q r).map ratio =
      volume.withDensity (fun b => ENNReal.ofReal (ratioPDFReal a (p / q) r b)) := by
  ext s hs
  let f : ℝ → ℝ≥0∞ := s.indicator 1
  have hf : Measurable f := measurable_const.indicator hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, ← lintegral_indicator_one hs]
  change (∫⁻ x, f x ∂(Joint a p q r).map ratio) = _
  rw [lintegral_map hf measurable_ratio, integrate_ratio ha hp hq hr hr1 hf]
  apply lintegral_congr
  intro b
  rw [radial_mass ha hp hq hr hr1 b]
  by_cases hb : b ∈ s <;> simp [f, hb]

end RatioLaw

/-- For methylated and unmethylated intensities with the Wicksell–Kibble bivariate
gamma law `ProbabilityTheory.WicksellKibble.jointPDF` with common shape `α`, rates
`rateM, rateU` and correlation parameter `ρ`, `b = M / (M + U)` lies in `(0, 1)` almost surely
and has Lebesgue density `ratioPDFReal α θ ρ` with `θ = rateM / rateU`. The marginals have gamma
shape `α` and rates `rateM, rateU`, their Pearson correlation is `ρ`, and `θ = E[U] / E[M]`. In
terms of the rates this density is the source's Eq. (9) (`ratioPDFReal_eq_rates`).

`HasLaw` includes almost-everywhere measurability and equality of the pushforward
measure. Positivity of the intensities follows almost surely from the joint support.
The gamma moment prerequisite is `ProbabilityTheory.lintegral_gammaPDF_mul_rpow`.

Boundary context from the source: as `ρ → 0`, the density recovers the ratio law of
independent gammas with common shape; when their rates are also equal, this is
`ProbabilityTheory.betaMeasure α α`. These limiting remarks are not additional
conclusions of this wanted statement, whose correlation parameter is strictly positive.

Source: L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid,
"A statistical model for the analysis of beta values in DNA methylation studies",
BMC Bioinformatics 17 (2016), 480, Propositions 1–2, Equations (6)–(10),
https://doi.org/10.1186/s12859-016-1347-4. -/
public theorem betaValue_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M U : Ω → ℝ)
    (α rateM rateU ρ : ℝ) (hα : 0 < α) (hrateM : 0 < rateM) (hrateU : 0 < rateU)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hMU : HasLaw (fun ω => (M ω, U ω)) (volume.withDensity (jointPDF α rateM rateU ρ)) P) :
    (∀ᵐ ω ∂P, 0 < M ω ∧ 0 < U ω ∧
      0 < M ω / (M ω + U ω) ∧ M ω / (M ω + U ω) < 1) ∧
    HasLaw M (gammaMeasure α rateM) P ∧
    HasLaw U (gammaMeasure α rateU) P ∧
    covariance M U P / Real.sqrt (variance M P * variance U P) = ρ ∧
    HasLaw (fun ω => M ω / (M ω + U ω))
      (volume.withDensity fun b => ENNReal.ofReal (ratioPDFReal α (rateM / rateU) ρ b)) P ∧
    rateM / rateU = (∫ ω, U ω ∂P) / (∫ ω, M ω ∂P) := by
  have hm : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gammaMeasure α rateM)
      (Joint α rateM rateU ρ) :=
    ⟨measurable_fst.aemeasurable, marginal_fst hα hrateM hrateU hρ hρ₁⟩
  have hu : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gammaMeasure α rateU)
      (Joint α rateM rateU ρ) :=
    ⟨measurable_snd.aemeasurable, marginal_snd hα hrateM hrateU hρ hρ₁⟩
  have hM : HasLaw M (gammaMeasure α rateM) P := hm.comp hMU
  have hU : HasLaw U (gammaMeasure α rateU) P := hu.comp hMU
  have hS : Measurable (fun z : ℝ × ℝ => 0 < z.1 ∧ 0 < z.2) := by
    apply measurableSet_setOfPred.mp
    exact (measurable_fst measurableSet_Ioi).inter (measurable_snd measurableSet_Ioi)
  have hn : ∀ᵐ ω ∂P, 0 < M ω ∧ 0 < U ω :=
    (hMU.ae_iff hS).mpr (ae_pos_joint α rateM rateU ρ)
  have hlaw : HasLaw ratio
      (volume.withDensity fun b => ENNReal.ofReal (ratioPDFReal α (rateM / rateU) ρ b))
      (Joint α rateM rateU ρ) :=
    ⟨measurable_ratio.aemeasurable, ratio_pushforward hα hrateM hrateU hρ hρ₁⟩
  refine ⟨?_, hM, hU, crossing hα hrateM hrateU hρ hρ₁ hMU hM hU hn, hlaw.comp hMU, ?_⟩
  · filter_upwards [hn] with ω h
    exact ⟨h.1, h.2, div_pos h.1 (add_pos h.1 h.2),
      (div_lt_one (add_pos h.1 h.2)).mpr (lt_add_of_pos_right _ h.2)⟩
  · rw [hM.integral_eq.trans (integral_id_gammaMeasure hα hrateM),
      hU.integral_eq.trans (integral_id_gammaMeasure hα hrateU)]
    field_simp [hα.ne', hrateM.ne', hrateU.ne']

end WantedExt.Biology.WicksellKibbleBetaValueWanted
