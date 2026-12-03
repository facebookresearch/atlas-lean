/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Survival.CopulaCensoring
public import Mathlib.Probability.Distributions.Exponential

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real MathlibExt.Probability
open MathlibExt.Probability.Statistics.CountingProcess.ContinuousTime

namespace MathlibExtTest.Probability.Statistics.Survival.CopulaCensoring

-- Independent exponential survival and censoring times with rates `r` and `κ`.
private theorem expPair_marginals {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) :
    ((expMeasure r).prod (expMeasure κ)).fst = expMeasure r ∧
      ((expMeasure r).prod (expMeasure κ)).snd = expMeasure κ := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hκ
  exact ⟨by simp, by simp⟩

-- The exponential law has the density `exponentialPDFReal`.
private theorem expMeasure_eq_withDensity (r : ℝ) :
    expMeasure r = volume.withDensity fun t => ENNReal.ofReal (exponentialPDFReal r t) :=
  rfl

/-- **Independent exponential times: the observed-failure density.** For independent exponential
survival and censoring times with rates `r, κ > 0`, the sub-density of `(Y, Δ = 1)` is
`f_T(y) {1 - F_C(y)}`, which is `r e^{-(r + κ) y}` for `y ≥ 0` and `0` for `y < 0`. -/
example {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) {B : Set ℝ} (hB : MeasurableSet B) :
    jointCensoredObsLaw ((expMeasure r).prod (expMeasure κ)) (B ×ˢ {true}) =
      ∫⁻ y in B, ENNReal.ofReal (if 0 ≤ y then r * exp (-((r + κ) * y)) else 0) := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hκ
  have hpage := copula_dependent_censoring_observed_density ((expMeasure r).prod (expMeasure κ))
    (fT := exponentialPDFReal r) (fC := exponentialPDFReal κ) (exponentialPDFReal_nonneg hr)
    (exponentialPDFReal_nonneg hκ) (measurable_exponentialPDFReal r)
    (measurable_exponentialPDFReal κ)
    (by rw [(expPair_marginals hr hκ).1, expMeasure_eq_withDensity])
    (by rw [(expPair_marginals hr hκ).2, expMeasure_eq_withDensity])
  rw [(hpage.2.2.2.2 (by simp)).2.1 B hB, (expPair_marginals hr hκ).2]
  refine lintegral_congr fun y => ?_
  rw [cdf_expMeasure_eq hκ, exponentialPDFReal, gammaPDFReal]
  split_ifs with hy
  · simp only [rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one]
    rw [sub_sub_cancel, mul_assoc, ← exp_add]
    ring_nf
  · simp

/-- **Independent exponential times: the probability of an observed failure.** For independent
exponential survival and censoring times with rates `r, κ > 0`, `P(Δ = 1) = r / (r + κ)`. -/
example {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) :
    jointCensoredObsLaw ((expMeasure r).prod (expMeasure κ)) (univ ×ˢ {true}) =
      ENNReal.ofReal (r / (r + κ)) := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hκ
  have hrk : 0 < r + κ := add_pos hr hκ
  have hpage := copula_dependent_censoring_observed_density ((expMeasure r).prod (expMeasure κ))
    (fT := exponentialPDFReal r) (fC := exponentialPDFReal κ) (exponentialPDFReal_nonneg hr)
    (exponentialPDFReal_nonneg hκ) (measurable_exponentialPDFReal r)
    (measurable_exponentialPDFReal κ)
    (by rw [(expPair_marginals hr hκ).1, expMeasure_eq_withDensity])
    (by rw [(expPair_marginals hr hκ).2, expMeasure_eq_withDensity])
  rw [(hpage.2.2.2.2 (by simp)).2.1 univ MeasurableSet.univ,
    (expPair_marginals hr hκ).2, setLIntegral_univ]
  have h : ∀ y, ENNReal.ofReal (exponentialPDFReal r y * (1 - cdf (expMeasure κ) y)) =
      ENNReal.ofReal (r / (r + κ)) * exponentialPDF (r + κ) y := by
    intro y
    rw [exponentialPDF, ← ENNReal.ofReal_mul (div_nonneg hr.le hrk.le), cdf_expMeasure_eq hκ,
      exponentialPDFReal, exponentialPDFReal, gammaPDFReal, gammaPDFReal]
    split_ifs with hy
    · simp only [rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one]
      congr 1
      rw [sub_sub_cancel, mul_assoc, ← exp_add]
      field_simp
      ring_nf
    · simp
  simp_rw [h]
  rw [lintegral_const_mul (f := exponentialPDF (r + κ)) _
      (measurable_exponentialPDFReal (r + κ)).ennreal_ofReal,
    lintegral_exponentialPDF_eq_one hrk, mul_one]

/-- **Independent exponential times satisfy the hypotheses of the joint-density case.** For
independent exponential times with rates `r, κ > 0` and the independence copula `u v`, the joint
law has a density and the copula has continuous first partial derivatives, so the conditional
distribution function of `C` given `T = t` is `h_{C|T}(F_C(c) | F_T(t)) = F_C(c)` for almost every
`t`. -/
example {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) (c : ℝ) :
    ∀ᵐ t ∂(expMeasure r),
      condCDF ((expMeasure r).prod (expMeasure κ)) t c = cdf (expMeasure κ) c := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hκ
  have hac : (expMeasure r).prod (expMeasure κ) ≪ volume := by
    rw [Measure.volume_eq_prod]
    exact (withDensity_absolutelyContinuous _ _).prod (withDensity_absolutelyContinuous _ _)
  have hμ𝒞 : ∀ t c', ((expMeasure r).prod (expMeasure κ)).real (Iic t ×ˢ Iic c') =
      (fun u v : ℝ => u * v) (cdf ((expMeasure r).prod (expMeasure κ)).fst t)
        (cdf ((expMeasure r).prod (expMeasure κ)).snd c') := by
    intro t c'
    rw [(expPair_marginals hr hκ).1, (expPair_marginals hr hκ).2, measureReal_prod_prod,
      cdf_eq_real, cdf_eq_real]
  have hder₁ : ∀ u v : ℝ, deriv (fun u' => u' * v) u = v := fun u v =>
    (hasDerivAt_mul_const v).deriv
  have hder₂ : ∀ u v : ℝ, deriv (fun v' => u * v') v = u := fun u v =>
    (hasDerivAt_const_mul u).deriv
  have hpage := copula_dependent_censoring_observed_density ((expMeasure r).prod (expMeasure κ))
    (fT := exponentialPDFReal r) (fC := exponentialPDFReal κ) (exponentialPDFReal_nonneg hr)
    (exponentialPDFReal_nonneg hκ) (measurable_exponentialPDFReal r)
    (measurable_exponentialPDFReal κ)
    (by rw [(expPair_marginals hr hκ).1, expMeasure_eq_withDensity])
    (by rw [(expPair_marginals hr hκ).2, expMeasure_eq_withDensity])
  have h := (hpage.2.2.1 hac (fun u v : ℝ => u * v) isCopula_mul hμ𝒞
    (fun u _ v _ => (hasDerivAt_mul_const v).differentiableAt)
    (fun u _ v _ => (hasDerivAt_const_mul u).differentiableAt)
    (by simp only [hder₁]; exact continuous_snd.continuousOn)
    (by simp only [hder₂]; exact continuous_fst.continuousOn)).2.1 c
  rw [(expPair_marginals hr hκ).1] at h
  simp only [hder₁, (expPair_marginals hr hκ).2] at h
  exact h

end MathlibExtTest.Probability.Statistics.Survival.CopulaCensoring
