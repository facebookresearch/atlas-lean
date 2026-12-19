/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import MathlibExt.Probability.Distributions.ExponentialMoments
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import MathlibExt.Analysis.SpecialFunctions.Gamma.IteratedDerivOne
import MathlibExt.Probability.Statistics.Measurement.AffineLaws
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace InformationTheory

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal

private theorem unitExp_log_moments :
    MemLp Real.log 2 (expMeasure 1) ∧
      (∫ x, log x ∂expMeasure 1) = -eulerMascheroniConstant ∧
      variance Real.log (expMeasure 1) = π ^ 2 / 6 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hsq : Integrable (fun x : ℝ => log x ^ 2) (expMeasure 1) := by
    apply (integrable_expMeasure_iff one_pos).2
    simpa [mul_comm] using Complex.integrableOn_log_pow_mul_exp_neg 2
  have hm : MemLp Real.log 2 (expMeasure 1) :=
    (memLp_two_iff_integrable_sq Real.measurable_log.aestronglyMeasurable).2 hsq
  have m₁ : (∫ x, log x ∂expMeasure 1) = -eulerMascheroniConstant := by
    rw [integral_expMeasure_eq_setIntegral one_pos, eulerMascheroniConstant_eq_neg_integral_log]
    simp [mul_comm]
  have m₂ : (∫ x, log x ^ 2 ∂expMeasure 1) = eulerMascheroniConstant ^ 2 + π ^ 2 / 6 := by
    rw [integral_expMeasure_eq_setIntegral one_pos]
    simpa [mul_comm] using Complex.integral_log_pow_mul_exp_neg_two_three_four.1
  refine ⟨hm, m₁, ?_⟩
  rw [variance_eq_sub hm]
  change (∫ x, log x ^ 2 ∂expMeasure 1) - (∫ x, log x ∂expMeasure 1) ^ 2 = _
  rw [m₁, m₂]
  ring

/-- **Information mean and variance for exponential versus gamma testing.**
Let `a > 0`. Take the unit-rate exponential law `P` as the null and the gamma law `Q`
with shape `a` and rate one as the alternative. The log-likelihood ratio `log (dP/dQ)` equals
`log Γ(a) + (1-a) log x` for `P`-almost every `x`, where `Γ` is the gamma function. The KL
divergence `D(P‖Q)` is finite and equals `log Γ(a) + (a-1) γ` nats, where `γ` is the
Euler–Mascheroni constant. The variance of the log-likelihood ratio under `P` is
`(a-1)² π²/6` nats². Logarithms are natural.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author
edition of August 16, 2024, Exercise III.18(a), (III.4)–(III.5), p. 333, asks for
the Stein exponent for these two laws. Theorem 14.14, p. 287, identifies it with
null-to-alternative KL. The likelihood-ratio identity, KL value and information variance
are derived here; no operational error limit is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exponential_gamma_information_moments {a : ℝ} (ha : 0 < a) :
    let P := expMeasure 1
    let Q := gammaMeasure a 1
    llr P Q =ᵐ[P] (fun x => (1 - a) * log x + log (Gamma a)) ∧
      klDiv P Q ≠ ⊤ ∧
      (klDiv P Q).toReal = log (Gamma a) + (a - 1) * eulerMascheroniConstant ∧
      variance (llr P Q) P = (a - 1) ^ 2 * π ^ 2 / 6 := by
  intro P Q
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_gammaMeasure ha one_pos
  let L := fun x : ℝ => (1 - a) * log x + log (Gamma a)
  let w := fun x : ℝ => ENNReal.ofReal (exp (L x))
  have hw : Measurable w := by dsimp [w, L]; fun_prop
  have hG := Gamma_pos_of_pos ha
  -- The gamma density times exp(L) is the exponential density. Only the point
  -- x = 0 needs to be discarded; on the negative half-line both densities vanish.
  have hm : Q.withDensity w = P := by
    change (volume.withDensity (gammaPDF a 1)).withDensity w =
      volume.withDensity (gammaPDF 1 1)
    rw [← withDensity_mul volume (measurable_gammaPDF a 1) hw]
    apply withDensity_congr_ae
    have nz : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [nz] with x hx
    change gammaPDF a 1 x * w x = gammaPDF 1 1 x
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · simp [gammaPDF, gammaPDFReal, not_le.mpr hneg]
    · have hpow := rpow_pos_of_pos hpos (a - 1)
      have he : L x = log (Gamma a) - log (x ^ (a - 1)) := by
        dsimp only [L]
        rw [log_rpow hpos]
        ring
      have hwx : exp (L x) = Gamma a / x ^ (a - 1) := by
        rw [he, exp_sub, exp_log hG, exp_log hpow]
      change ENNReal.ofReal (gammaPDFReal a 1 x) * ENNReal.ofReal (exp (L x)) =
        ENNReal.ofReal (gammaPDFReal 1 1 x)
      rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha one_pos x)]
      congr 1
      rw [hwx]
      simp only [gammaPDFReal, ite_eq_left hpos.le, one_rpow, one_mul, Gamma_one, sub_self,
        rpow_zero, div_one, mul_one]
      field_simp [hG.ne', hpow.ne']
  have hac : P ≪ Q := hm ▸ withDensity_absolutelyContinuous Q w
  let _ : IsProbabilityMeasure (Q.withDensity w) := by rw [hm]; infer_instance
  have hrn : P.rnDeriv Q =ᵐ[Q] w := by
    simpa only [hm] using Measure.rnDeriv_withDensity Q hw
  have hll : llr P Q =ᵐ[P] L := by
    filter_upwards [hac.ae_eq hrn] with x hx
    change log ((P.rnDeriv Q x).toReal) = L x
    rw [hx]
    simp [w, (exp_pos (L x)).le]
  obtain ⟨h₂, hmean, hvar⟩ := unitExp_log_moments
  have hi : Integrable Real.log P := h₂.integrable one_le_two
  have hLi : Integrable L P :=
    (hi.const_mul (1 - a)).add (integrable_const (log (Gamma a)))
  have hlli : Integrable (llr P Q) P := (integrable_congr hll).2 hLi
  refine ⟨hll, klDiv_ne_top hac hlli, ?_, ?_⟩
  · rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hll]
    change (∫ x, ((1 - a) * log x + log (Gamma a)) ∂P) = _
    rw [integral_const_mul_add_const hi, hmean]
    ring
  · rw [variance_congr hll]
    change variance (fun x => (1 - a) * log x + log (Gamma a)) P = _
    rw [variance_const_mul_add_const hi.aestronglyMeasurable, hvar]
    ring

end InformationTheory
