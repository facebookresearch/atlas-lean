/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Tweedie
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# A Gaussian location posterior as an observation law

A finite nonzero measure `P` gives relative weights to real observations `x`. Multiplying it
by the physical Gaussian density at `x + d` and normalizing gives a probability law. Its
moments reuse Tweedie's identities at the reflected argument `μ - d`. Differentiating with
respect to the displacement `d` rather than the location reverses the sign of the mean correction.
-/

@[expose] public noncomputable section

open MeasureTheory Real
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- Integral of the displaced Gaussian kernel, with `v` its variance, not its standard deviation.
For a finite nonzero placement measure this is a positive normalizing constant. It is zero
for the zero measure, and the Bochner integral is also zero when the kernel is not integrable. -/
def shiftedGaussianMass (P : Measure ℝ) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) : ℝ :=
  gaussianMixtureDensity P v (μ - d)

/-- The displacement-coordinate kernel is the physical Gaussian density at `x + d`. -/
theorem gaussianPDFReal_reflected_location (μ : ℝ) (v : ℝ≥0) (x d : ℝ) :
    gaussianPDFReal x v (μ - d) = gaussianPDFReal μ v (x + d) := by
  simp only [gaussianPDFReal_def]
  rw [show (μ - d - x) ^ 2 = (x + d - μ) ^ 2 by ring]

/-- Tilt the placement measure by the Gaussian likelihood. The law is normalized when the
placement measure is finite and nonzero. -/
def weightedGaussianObservation (P : Measure ℝ) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) : Measure ℝ :=
  P.tilted (fun x => log (gaussianPDFReal x v (μ - d)))

private theorem exp_log_kernel (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    (fun x => exp (log (gaussianPDFReal x v (μ - d)))) = fun x => gaussianPDFReal x v (μ - d) :=
  funext fun x => exp_log (gaussianPDFReal_pos x v (μ - d) (NeZero.ne v))

private theorem integrable_logWeight_exp (P : Measure ℝ) [IsFiniteMeasure P] [NeZero P]
    (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    Integrable (fun x => exp (log (gaussianPDFReal x v (μ - d)))) P := by
  rw [exp_log_kernel]
  by_contra h
  exact (gaussianMixtureDensity_pos P (v := v) (μ - d)).ne' (integral_undef h)

instance (P : Measure ℝ) [IsFiniteMeasure P] [NeZero P] (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    IsProbabilityMeasure (weightedGaussianObservation P μ v d) :=
  isProbabilityMeasure_tilted (integrable_logWeight_exp P μ v d)

/-- Integrating against the Gaussian tilt gives the weighted integral divided by the kernel mass.
For a finite nonzero `P` (or whenever the kernel has positive finite integral), the tilt is a
probability measure, and this ratio is the expectation of an observable integrable under it.
The identity itself uses totalized Bochner integration and division: for `P = 0` even `h = 1`
gives zero on both sides, not an expectation under a probability law. -/
theorem integral_weightedGaussianObservation (P : Measure ℝ) (μ : ℝ) (v : ℝ≥0) [NeZero v]
    (d : ℝ) (h : ℝ → ℝ) :
    (∫ x, h x ∂weightedGaussianObservation P μ v d) =
      (∫ x, h x * gaussianPDFReal μ v (x + d) ∂P) / shiftedGaussianMass P μ v d := by
  rw [weightedGaussianObservation, integral_tilted, ← integral_div]
  simp only [smul_eq_mul, Real.exp_log (gaussianPDFReal_pos _ _ _ (NeZero.ne v)),
    shiftedGaussianMass, gaussianMixtureDensity]
  congr 1
  ext x
  rw [← gaussianPDFReal_reflected_location]
  ring

private theorem integral_obs_eq_posterior (P : Measure ℝ) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    (∫ x, x ∂weightedGaussianObservation P μ v d) = gaussianPosteriorMean P v (μ - d) := by
  rw [integral_weightedGaussianObservation, gaussianPosteriorMean]
  simp only [← gaussianPDFReal_reflected_location, shiftedGaussianMass]

/-- Mean of the weighted observation, differentiating the normalizer in the displacement
coordinate. The chain rule contributes a minus sign. -/
theorem integral_weightedGaussianObservation_id (P : Measure ℝ) [IsFiniteMeasure P] [NeZero P]
    (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    (∫ x, x ∂weightedGaussianObservation P μ v d) = μ - d -
      v * deriv (shiftedGaussianMass P μ v) d / shiftedGaussianMass P μ v d := by
  rw [integral_obs_eq_posterior, gaussianPosteriorMean_eq_add_mul_deriv_log,
    ((hasDerivAt_gaussianMixtureDensity P (v := v) (μ - d)).log
      (gaussianMixtureDensity_pos P (v := v) (μ - d)).ne').deriv]
  have hd : deriv (shiftedGaussianMass P μ v) d = -deriv (gaussianMixtureDensity P v) (μ - d) :=
    deriv_comp_const_sub _ _ _
  rw [hd, (hasDerivAt_gaussianMixtureDensity P (v := v) _).deriv, shiftedGaussianMass]
  ring

/-- Variance of an actual observation under the normalized law. A bounded interval carrying
all placement mass ensures the identity is square-integrable. Reflection leaves the second
logarithmic derivative unchanged. -/
theorem variance_weightedGaussianObservation (P : Measure ℝ) [IsFiniteMeasure P] [NeZero P]
    {a b : ℝ} (hab : ∀ᵐ x ∂P, x ∈ Set.Icc a b) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    Var[id; weightedGaussianObservation P μ v d] = v * (1 + v *
      deriv (deriv fun k => log (shiftedGaussianMass P μ v k)) d) := by
  have hbound : ∀ᵐ x ∂weightedGaussianObservation P μ v d, x ∈ Set.Icc a b :=
    (tilted_absolutelyContinuous _ _).ae_le hab
  have hL : MemLp (id : ℝ → ℝ) 2 (weightedGaussianObservation P μ v d) :=
    MemLp.of_bound (by fun_prop) (max |a| |b|) (hbound.mono fun x hx => by
      simpa only [id_eq, Real.norm_eq_abs] using abs_le_max_abs_abs hx.1 hx.2)
  rw [variance_eq_sub hL]
  change (∫ x, x ^ 2 ∂weightedGaussianObservation P μ v d) -
    (∫ x, x ∂weightedGaussianObservation P μ v d) ^ 2 = _
  rw [integral_obs_eq_posterior, integral_weightedGaussianObservation]
  simp_rw [← gaussianPDFReal_reflected_location]
  change gaussianPosteriorSecondMoment P v (μ - d) - gaussianPosteriorMean P v (μ - d) ^ 2 = _
  rw [gaussianPosteriorSecondMoment_sub_sq_eq]
  let f := fun y => log (gaussianMixtureDensity P v y)
  have h : deriv (fun k => log (shiftedGaussianMass P μ v k)) = fun k => -deriv f (μ - k) :=
    funext fun k => deriv_comp_const_sub f μ k
  rw [h, deriv.fun_neg, deriv_comp_const_sub, neg_neg]

/-- The derivative of the physical Gaussian PDF in its argument. Specializing the mixture
score to a point mass avoids any separate convention for the scale parameter. -/
theorem hasDerivAt_gaussianPDFReal_argument (μ : ℝ) (v : ℝ≥0) [NeZero v] (y : ℝ) :
    HasDerivAt (gaussianPDFReal μ v) ((μ - y) / v * gaussianPDFReal μ v y) y := by
  convert hasDerivAt_gaussianMixtureDensity (Measure.dirac μ) (v := v) y using 1
  · ext t
    simp [gaussianMixtureDensity]
  · simp

/-- Differentiating the weighted normalizer amounts to integrating the physical density's
first derivative; differentiation under the integral follows from the finite-mixture theorem. -/
theorem hasDerivAt_shiftedGaussianMass (P : Measure ℝ) [IsFiniteMeasure P]
    (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) : HasDerivAt (shiftedGaussianMass P μ v)
      (∫ x, (μ - (x + d)) / v * gaussianPDFReal μ v (x + d) ∂P) d := by
  have h := (hasDerivAt_gaussianMixtureDensity P (v := v) (μ - d)).comp_const_sub μ d
  apply h.congr_deriv
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [gaussianPDFReal_reflected_location]
  ring

end ProbabilityTheory
