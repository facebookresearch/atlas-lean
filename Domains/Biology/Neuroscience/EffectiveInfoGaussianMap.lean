/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import MathlibExt.InformationTheory.GaussianEntropy
public import MathlibExt.Probability.Distributions.GaussianConditioning
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Effective information under a uniform intervention

For the additive Gaussian channel, effective information is the mutual information of the
intervened input and its noisy output. The log-Jacobian expression instead uses the entropy of
the **noiseless** image of the input cube. We compute that expression without identifying the
two output entropies or claiming a rate for their difference.
-/

@[expose] public section

namespace GaussianMapInformation

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

local notation "V[" n "]" => (Fin n → ℝ)
local notation "Q[" n "," L "]" => Metric.closedBall (0 : Fin n → ℝ) (L : ℝ)

/-- The intervention law is Lebesgue measure conditioned on the cube `[-L,L]ⁿ`, the
closed ball about zero for the coordinate supremum norm.
Hypotheses: `n` is a natural number and `L` is a strictly positive real half-width.
Sources: J. Zhang and K. Liu, *Neural Information Squeezer for Causal Emergence*, §3.3.3,
Theorem 1, Eq. (16), doi:10.3390/e25010026. -/
noncomputable def cubeIntervention (n : ℕ) (L : Set.Ioi (0 : ℝ)) : ProbabilityMeasure V[n] :=
  ⟨ProbabilityTheory.cond volume Q[n,L], by
    apply cond_isProbabilityMeasure_of_finite
    · rw [Real.volume_pi_closedBall _ L.property.le]
      exact (ENNReal.ofReal_pos.mpr (pow_pos (mul_pos zero_lt_two L.property) _)).ne'
    · rw [Real.volume_pi_closedBall _ L.property.le]
      exact ENNReal.ofReal_ne_top⟩

/-- Effective information in nats is the KL divergence of the law of `(X, f(X) + ε)` from the
product of its marginals. The uniform intervention `X` on `[-L,L]ⁿ` is independent of the
noise, whose coordinates are independent centered Gaussians of variances `σᵢ²`.
Hypotheses: `n` is natural, `L > 0`, `f : ℝⁿ → ℝⁿ` is measurable, and every `σᵢ ≥ 0`.
Zero deviations are allowed as point masses. The divergence can take the value infinity.
Sources: Zhang and Liu, *Neural Information Squeezer for Causal Emergence*, §3.3.3,
Eqs. (15)–(16) and Appendix B, Eq. (A6), doi:10.3390/e25010026. -/
noncomputable def effectiveInformation {n : ℕ} (L : Set.Ioi (0 : ℝ)) (f : V[n] → V[n])
    (hf : Measurable f) (σ : Fin n → ℝ≥0) : ℝ≥0∞ :=
  let ν := Measure.pi fun i => gaussianReal 0 (σ i ^ 2)
  let joint := (cubeIntervention n L : Measure V[n]) ⊗ₘ MetaMathlibExt.noiseKernel f hf ν
  klDiv joint (joint.fst.prod joint.snd)

/-- A map constant on the intervention cube has exactly zero effective information: the noisy
output has the same translated Gaussian law for every intervened input.
Hypotheses: `n` is natural, `L > 0`, all `σᵢ ≥ 0`, and the measurable map `f : ℝⁿ → ℝⁿ`
is equal to a fixed vector `c` throughout `[-L,L]ⁿ`; no condition off the cube is needed.
Sources: Zhang and Liu, *Neural Information Squeezer for Causal Emergence*, Appendix B,
Eqs. (A12)–(A14), doi:10.3390/e25010026. The exact equality is derived here. -/
theorem effectiveInformation_eq_zero_of_constantOn {n : ℕ} (L : Set.Ioi (0 : ℝ))
    (f : V[n] → V[n]) (hf : Measurable f) (σ : Fin n → ℝ≥0) (c : V[n])
    (hc : ∀ x ∈ Q[n,L], f x = c) : effectiveInformation L f hf σ = 0 := by
  let ν := Measure.pi fun i => gaussianReal 0 (σ i ^ 2)
  let τ := ν.map (c + ·)
  have hκ : MetaMathlibExt.noiseKernel f hf ν =ᵐ[(cubeIntervention n L : Measure V[n])]
      Kernel.const V[n] τ := by
    apply ae_cond_of_forall_mem measurableSet_closedBall
    intro x hx
    rw [MetaMathlibExt.noiseKernel_apply, hc x hx, Kernel.const_apply]
  unfold effectiveInformation
  change klDiv (_ ⊗ₘ MetaMathlibExt.noiseKernel f hf ν) _ = 0
  rw [Measure.compProd_congr hκ, Measure.compProd_const, Measure.fst_prod, Measure.snd_prod]
  exact klDiv_self _

/-- On the image of the intervention cube the inverse-Jacobian density is
`1 / ((2L)ⁿ |det Df(x)|)`, evaluated at the preimage `x` of the output; it is zero off the
image. This gives the noiseless signal density when change of variables applies.
Hypotheses: `n` is natural, `L > 0`, and `f : ℝⁿ → ℝⁿ`. The formula as a function is total:
on nonunique fibers it chooses one preimage, and Lean assigns zero to an inverse of zero.
Sources: Zhang and Liu, *Neural Information Squeezer for Causal Emergence*, Appendix B,
Eqs. (A9)–(A10), doi:10.3390/e25010026; here applied only to the noiseless image. -/
noncomputable def signalDensity {n : ℕ} (L : Set.Ioi (0 : ℝ)) (f : V[n] → V[n]) : V[n] → ℝ :=
  (f '' Q[n,L]).indicator fun y =>
    (((2 * (L : ℝ)) ^ n) * |(fderiv ℝ f (Function.invFunOn f Q[n,L] y)).det|)⁻¹

private theorem density_at_image {n : ℕ} (L : Set.Ioi (0 : ℝ)) (f : V[n] → V[n])
    (hi : Set.InjOn f Q[n,L]) {x : V[n]} (hx : x ∈ Q[n,L]) :
    signalDensity L f (f x) = ((2 * (L : ℝ)) ^ n * |(fderiv ℝ f x).det|)⁻¹ := by
  rw [signalDensity, Set.indicator_of_mem (Set.mem_image_of_mem f hx), hi.leftInvOn_invFunOn hx]

/-- Integrating any real test function `g` against the inverse-Jacobian density over the image
of the cube gives its expectation at `f(X)` under the uniform intervention. In particular,
bounded measurable tests identify the noiseless output law.
Hypotheses: `n` is natural, `L > 0`, `f : ℝⁿ → ℝⁿ` is differentiable, injective on
`[-L,L]ⁿ`, and its derivative has nonzero determinant at every point of that cube. No
regularity of `g` is needed for the identity of totalized Bochner integrals.
Sources: Zhang and Liu, *Neural Information Squeezer for Causal Emergence*, Appendix B,
Eq. (A9), doi:10.3390/e25010026. Exact noiseless change of variables derived here. -/
theorem integral_signalDensity_mul {n : ℕ} (L : Set.Ioi (0 : ℝ)) (f : V[n] → V[n])
    (hf : Differentiable ℝ f) (hi : Set.InjOn f Q[n,L])
    (hj : ∀ x ∈ Q[n,L], (fderiv ℝ f x).det ≠ 0) (g : V[n] → ℝ) :
    ∫ y in f '' Q[n,L], signalDensity L f y * g y =
      ∫ x, g (f x) ∂(cubeIntervention n L : Measure V[n]) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_closedBall
    (fun x _ => (hf x).hasFDerivAt.hasFDerivWithinAt) hi]
  change _ = ∫ x, g (f x) ∂(volume Q[n,L])⁻¹ • volume.restrict Q[n,L]
  have hw := mul_pos zero_lt_two L.property
  rw [integral_smul_measure, ENNReal.toReal_inv, Real.volume_pi_closedBall _ L.property.le,
    Fintype.card_fin, ENNReal.toReal_ofReal (pow_nonneg hw.le _), smul_eq_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro x hx
  change |(fderiv ℝ f x).det| * (signalDensity L f (f x) * g (f x)) = _
  rw [density_at_image L f hi hx, mul_inv_rev]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr (hj x hx)), one_mul]

/-- The small-noise estimate subtracts the sum of the one-dimensional Gaussian noise entropies
from the noiseless signal entropy, the integral of `-p log p` on the image of the cube, with
`p = signalDensity L f`. It does not substitute this estimate for actual mutual information.
Hypotheses: `n` is natural, `L > 0`, `f : ℝⁿ → ℝⁿ` and every noise deviation `σᵢ` is positive.
The integral represents the signal entropy for an injective differentiable map on the cube
with nonsingular Jacobian and integrable log density; otherwise it is a totalized expression.
Sources: Zhang and Liu, *Neural Information Squeezer for Causal Emergence*, Appendix B,
Eqs. (A7)–(A11), doi:10.3390/e25010026. -/
noncomputable def entropyEstimate {n : ℕ} (L : Set.Ioi (0 : ℝ)) (f : V[n] → V[n])
    (σ : Fin n → ℝ≥0) (hσ : ∀ i, σ i ≠ 0) : ℝ :=
  (∫ y in f '' Q[n,L], signalDensity L f y * (-Real.log (signalDensity L f y))) -
    ∑ i, gaussEntropy (σ i ^ 2) (pow_ne_zero _ (hσ i))

private theorem sum_noise_entropy {n : ℕ} (σ : Fin n → ℝ≥0) (hσ : ∀ i, σ i ≠ 0) :
    ∑ i, gaussEntropy (σ i ^ 2) (pow_ne_zero _ (hσ i)) =
      n / 2 * (1 + Real.log (2 * Real.pi)) + ∑ i, Real.log (σ i : ℝ) := by
  have hterm (i : Fin n) : gaussEntropy (σ i ^ 2) (pow_ne_zero _ (hσ i)) =
      (1 + Real.log (2 * Real.pi)) / 2 + Real.log (σ i : ℝ) := by
    have hs : (σ i : ℝ) ≠ 0 := by exact_mod_cast hσ i
    rw [gaussEntropy_eq, NNReal.coe_pow, Real.log_mul (by positivity) (pow_ne_zero _ hs),
      Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp, Real.log_pow]
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The noiseless signal entropy minus Gaussian noise entropy equals the log-Jacobian estimate
`n log(2L) + E log |det Df(X)| − n(1 + log(2π))/2 − ∑ᵢ log σᵢ`, in nats. The expectation is
under the uniform intervention on the cube; this equality is for the estimate, not for EI.
Hypotheses: `n` is natural, `L > 0`, all `σᵢ > 0`, and `f : ℝⁿ → ℝⁿ` is continuously
differentiable, injective on `[-L,L]ⁿ`, with nonzero Jacobian determinant throughout the cube.
Sources: Zhang and Liu, *Neural Information Squeezer for Causal Emergence*, Appendix B,
Eqs. (A7)–(A11), doi:10.3390/e25010026. The noiseless entropy identity is derived here. -/
theorem entropyEstimate_eq {n : ℕ} (L : Set.Ioi (0 : ℝ)) (f : V[n] → V[n])
    (hf : ContDiff ℝ 1 f) (hi : Set.InjOn f Q[n,L]) (hj : ∀ x ∈ Q[n,L], (fderiv ℝ f x).det ≠ 0)
    (σ : Fin n → ℝ≥0) (hσ : ∀ i, σ i ≠ 0) :
    entropyEstimate L f σ hσ = n * Real.log (2 * (L : ℝ)) +
      (∫ x, Real.log |(fderiv ℝ f x).det| ∂(cubeIntervention n L : Measure V[n])) -
      n / 2 * (1 + Real.log (2 * Real.pi)) - ∑ i, Real.log (σ i : ℝ) := by
  let U : Measure V[n] := cubeIntervention n L
  let J (x : V[n]) := |(fderiv ℝ f x).det|
  have hdet := ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv (by decide))
  have hc : ContinuousOn (fun x => Real.log (J x)) Q[n,L] :=
    hdet.abs.continuousOn.log fun x hx => abs_ne_zero.mpr (hj x hx)
  have hint : Integrable (fun x => Real.log (J x)) U := by
    change Integrable _ ((volume Q[n,L])⁻¹ • volume.restrict Q[n,L])
    apply (hc.integrableOn_compact (μ := volume) (isCompact_closedBall _ _)).smul_measure
    rw [Real.volume_pi_closedBall _ L.property.le]
    exact ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_pos.mpr (pow_pos (mul_pos zero_lt_two L.property) _)).ne'
  have hae : (fun x => -Real.log (signalDensity L f (f x))) =ᵐ[U]
      fun x => (n : ℝ) * Real.log (2 * (L : ℝ)) + Real.log (J x) := by
    apply ae_cond_of_forall_mem measurableSet_closedBall
    intro x hx
    change -Real.log (signalDensity L f (f x)) = _
    rw [density_at_image L f hi hx, Real.log_inv, neg_neg,
      Real.log_mul (pow_ne_zero _ (mul_pos zero_lt_two L.property).ne') (abs_ne_zero.mpr (hj x hx)),
      Real.log_pow]
  rw [entropyEstimate, integral_signalDensity_mul L f (hf.differentiable (by decide)) hi hj,
    sum_noise_entropy σ hσ]
  change (∫ x, -Real.log (signalDensity L f (f x)) ∂U) - _ = _
  have : IsProbabilityMeasure U := (cubeIntervention n L).property
  rw [integral_congr_ae hae, integral_add (integrable_const _) hint]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- Removing the common width term from the estimate per dimension leaves the mean
log-Jacobian per coordinate minus the Gaussian constant and mean log deviation. Thus at a
shared `L` the explicit `log(2L)` cancels between two such estimates; their intervention
expectations can still depend on `L`.
Hypotheses: `n > 0`, `L > 0`, all `σᵢ > 0`, and the continuously differentiable map
`f : ℝⁿ → ℝⁿ` is injective with nonsingular derivative throughout `[-L,L]ⁿ`.
Sources: Zhang and Liu, *Neural Information Squeezer for Causal Emergence*, §3.3.3,
Definitions 6–7 and Appendix B, Eq. (A11), doi:10.3390/e25010026. -/
theorem entropyEstimate_perDimension_sub_logWidth {n : ℕ} (hn : 0 < n) (L : Set.Ioi (0 : ℝ))
    (f : V[n] → V[n]) (hf : ContDiff ℝ 1 f) (hi : Set.InjOn f Q[n,L])
    (hj : ∀ x ∈ Q[n,L], (fderiv ℝ f x).det ≠ 0) (σ : Fin n → ℝ≥0) (hσ : ∀ i, σ i ≠ 0) :
    entropyEstimate L f σ hσ / n - Real.log (2 * (L : ℝ)) =
      (∫ x, Real.log |(fderiv ℝ f x).det| ∂(cubeIntervention n L : Measure V[n])) / n -
      (1 + Real.log (2 * Real.pi)) / 2 - (∑ i, Real.log (σ i : ℝ)) / n := by
  rw [entropyEstimate_eq L f hf hi hj]
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [h]
  ring

end GaussianMapInformation
