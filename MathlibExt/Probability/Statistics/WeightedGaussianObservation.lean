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
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq

/-!
# The posterior measure in a Gaussian location mixture

For a finite nonzero prior `P` and positive observation variance `v`, weighting `P` by the
Gaussian likelihood at `y` and normalizing gives a probability law on the location `x`.
Its mean and variance are Tweedie's posterior moments, even for priors without finite moments:
the Gaussian likelihood bounds the weighted squared distance to `y`.
-/

@[expose] public noncomputable section

open MeasureTheory Real
open scoped NNReal

namespace ProbabilityTheory

/-- Gaussian location posterior at observation `y`, with known variance `v > 0`.
For a finite nonzero prior `P` it is a probability measure. For `P = 0` it is the zero measure. -/
def gaussianLocationPosterior (P : Measure ℝ) (v : ℝ≥0) [NeZero v] (y : ℝ) : Measure ℝ :=
  P.tilted fun x => log (gaussianPDFReal x v y)

private theorem kernel_integrable (P : Measure ℝ) [IsFiniteMeasure P] [NeZero P]
    (v : ℝ≥0) [NeZero v] (y : ℝ) : Integrable (fun x => exp (log (gaussianPDFReal x v y))) P := by
  simp only [exp_log (gaussianPDFReal_pos _ _ _ (NeZero.ne v))]
  by_contra h
  exact (gaussianMixtureDensity_pos P (v := v) y).ne' (integral_undef h)

instance (P : Measure ℝ) [IsFiniteMeasure P] [NeZero P] (v : ℝ≥0) [NeZero v] (y : ℝ) :
    IsProbabilityMeasure (gaussianLocationPosterior P v y) :=
  isProbabilityMeasure_tilted (kernel_integrable P v y)

/-- The Gaussian likelihood ratio gives the posterior expectation for a finite nonzero prior,
positive variance, and a posterior-integrable observable. The integral identity itself holds
with totalized integration and division: for a zero prior even the integral of `1` is zero. -/
theorem integral_gaussianLocationPosterior (P : Measure ℝ) (v : ℝ≥0) [NeZero v] (y : ℝ)
    (h : ℝ → ℝ) : (∫ x, h x ∂gaussianLocationPosterior P v y) =
      (∫ x, h x * gaussianPDFReal x v y ∂P) / gaussianMixtureDensity P v y := by
  rw [gaussianLocationPosterior, integral_tilted, ← integral_div]
  simp only [smul_eq_mul, exp_log (gaussianPDFReal_pos _ _ _ (NeZero.ne v)), gaussianMixtureDensity]
  congr 1
  ext x
  ring

/-- With positive variance the integral of the location equals Tweedie's posterior mean ratio.
For finite nonzero `P` this is an expectation; for general `P` both sides are totalized. -/
theorem integral_gaussianLocationPosterior_id (P : Measure ℝ) (v : ℝ≥0) [NeZero v] (y : ℝ) :
    (∫ x, x ∂gaussianLocationPosterior P v y) = gaussianPosteriorMean P v y :=
  integral_gaussianLocationPosterior P v y id

/-- With positive variance the integral of the squared location equals Tweedie's second-moment
ratio. For finite nonzero `P` it is a finite second moment; the general identity is totalized. -/
theorem integral_gaussianLocationPosterior_sq (P : Measure ℝ) (v : ℝ≥0) [NeZero v] (y : ℝ) :
    (∫ x, x ^ 2 ∂gaussianLocationPosterior P v y) = gaussianPosteriorSecondMoment P v y :=
  integral_gaussianLocationPosterior P v y (· ^ 2)

private theorem centered_sq_bound (v : ℝ≥0) [NeZero v] (x y : ℝ) :
    (x - y) ^ 2 * gaussianPDFReal x v y ≤
      (√(4 * (v : ℝ))) ^ 2 * (√(2 * π * v))⁻¹ := by
  have hv : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne v))
  let ε := (4 * (v : ℝ))⁻¹
  have he : 0 < ε := by dsimp [ε]; positivity
  have h := Real.abs_mulExpNegMulSq_le (x := x - y) he
  have hs := sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
  have hs' : (mulExpNegMulSq ε (x - y)) ^ 2 ≤ (√(4 * (v : ℝ))) ^ 2 := by
    convert hs using 1
    simp [ε]
  have hex : (mulExpNegMulSq ε (x - y)) ^ 2 =
      (x - y) ^ 2 * exp (-(y - x) ^ 2 / (2 * v)) := by
    rw [mulExpNegSq_apply, mul_pow, ← Real.exp_nat_mul]
    congr 2
    dsimp [ε]
    field_simp
    ring
  rw [hex] at hs'
  simpa only [gaussianPDFReal, mul_assoc, mul_left_comm, mul_comm] using
    (mul_le_mul_of_nonneg_right hs' (by positivity : 0 ≤ (√(2 * π * v))⁻¹))

/-- For a finite nonzero prior and positive observation variance the Gaussian posterior has a
finite second moment, without any bounded-support or prior-moment assumption. -/
theorem memLp_id_gaussianLocationPosterior (P : Measure ℝ) [IsFiniteMeasure P] [NeZero P]
    (v : ℝ≥0) [NeZero v] (y : ℝ) : MemLp (id : ℝ → ℝ) 2 (gaussianLocationPosterior P v y) := by
  have hc : MemLp (fun x : ℝ => x - y) 2 (gaussianLocationPosterior P v y) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop), gaussianLocationPosterior,
      integrable_tilted_iff (kernel_integrable P v y)]
    simp only [exp_log (gaussianPDFReal_pos _ _ _ (NeZero.ne v)), smul_eq_mul]
    refine (integrable_const ((√(4 * (v : ℝ))) ^ 2 * (√(2 * π * v))⁻¹)).mono' (by fun_prop) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _)),
      mul_comm]
    exact centered_sq_bound v x y
  exact (memLp_congr_ae (ae_of_all _ fun x => by simp [Pi.add_apply] :
    ((fun x : ℝ => x - y) + fun _ => y) =ᵐ[gaussianLocationPosterior P v y] id)).mp
      (hc.add (memLp_const y))

/-- For every finite nonzero prior and positive observation variance the variance of the actual
posterior equals Tweedie's second moment minus its squared mean. -/
theorem variance_gaussianLocationPosterior (P : Measure ℝ) [IsFiniteMeasure P] [NeZero P]
    (v : ℝ≥0) [NeZero v] (y : ℝ) : Var[id; gaussianLocationPosterior P v y] =
      gaussianPosteriorSecondMoment P v y - gaussianPosteriorMean P v y ^ 2 := by
  rw [variance_eq_sub (memLp_id_gaussianLocationPosterior P v y)]
  exact congrArg₂ (· - ·) (integral_gaussianLocationPosterior_sq P v y)
    (congrArg (· ^ 2) (integral_gaussianLocationPosterior_id P v y))

/-- The derivative of the positive-variance Gaussian PDF in its observation argument,
obtained by specializing the Gaussian mixture score to a point prior. -/
theorem hasDerivAt_gaussianPDFReal_argument (μ : ℝ) (v : ℝ≥0) [NeZero v] (y : ℝ) :
    HasDerivAt (gaussianPDFReal μ v) ((μ - y) / v * gaussianPDFReal μ v y) y := by
  convert hasDerivAt_gaussianMixtureDensity (Measure.dirac μ) (v := v) y using 1
  · ext t
    simp [gaussianMixtureDensity]
  · simp

end ProbabilityTheory
