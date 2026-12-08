/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.HierarchicalCount
public import Domains.Biology.Omics.NBGammaOverdispersion
public import MathlibExt.Probability.Distributions.LogNormal
public import MathlibExt.Probability.Distributions.StudentT
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import MathlibExt.Probability.Distributions.GammaMoments
import MathlibExt.Probability.Distributions.NegativeBinomialMeasure

/-!
# Residual over-dispersion regression in BASiCS

Let `X_ij` be the count of gene `i` in cell `j`. In the BASiCS hierarchical Poisson–gamma model,
`X_ij ∣ μ_i, φ_j, ν_j, ρ_ij ∼ Poisson(φ_j ν_j μ_i ρ_ij)` with a technical effect
`ν_j ∼ Gamma(1/θ, 1/(s_j θ))` (shape, rate) and a biological effect
`ρ_ij ∼ Gamma(1/δ_i, 1/δ_i)`. Here `μ_i > 0` is the mean expression of gene `i`, `φ_j` and
`s_j` are cell normalization factors, `θ > 0` is the global technical noise and `δ_i > 0` is the
biological over-dispersion of gene `i`: `ρ_ij` has mean `1` and variance `δ_i`, and given `ν_j`
the count has mean `m = φ_j ν_j μ_i` and variance `m + δ_i m²`.

Over-dispersion is confounded with mean expression, so the regression model puts the joint
prior `μ_i ∼ log-N(0, s_μ²)`, `log δ_i = f(μ_i) + ε_i`, `ε_i ∼ t_η(0, σ²)` on each gene, with
the mean–dispersion trend `f(μ) = α₀ + α₁ log μ + ∑_{l=1}^{L} β_l exp(-½((log μ - m_l)/h_l)²)`.
The latent `ε_i = log δ_i - f(μ_i)` is the residual over-dispersion. Throughout, the degrees of
freedom `η` are a natural number, as `studentTMeasure` takes them (the default is `η = 5`);
non-integer `η` is not covered.

## Main definitions

* `technicalNoiseLaw θ s`, `biologicalNoiseLaw δ`: the laws of `ν_j` and `ρ_ij`.
* `grbf`, `trend`: the Gaussian radial basis functions and the trend `f`.
* `residualOverdispersion f μ δ = log δ - f(μ)`: residual over-dispersion.
* `residualPrior η σ²`: the scaled Student law `t_η(0, σ²)` of `ε_i`, for a natural number `η`.
* `jointPrior f s_μ² η σ²`: the joint prior of `(μ_i, δ_i)`;
  `logTKernel f η σ²`: the conditional law `δ_i ∣ μ_i ∼ log-t_η(f(μ_i), σ²)`.
* `tailProb`, `upProb`, `signStatistic`: posterior summaries of the residual change
  `ε_i^A - ε_i^B` between two populations, which the differential variability test thresholds.

## Main results

* `integral_biologicalNoiseLaw_poissonExposureLik`: integrating out `ρ_ij` gives the negative
  binomial likelihood with size `1/δ_i` and mean `φ_j ν_j μ_i`;
  `mean_variance_countKernel`: its mean `m` and variance `m + δ_i m²`.
* `map_residualOverdispersion_jointPrior`, `indepFun_residualOverdispersion_jointPrior`: under
  the joint prior the residual over-dispersion has law `t_η(0, σ²)` and is independent of the
  mean expression.
* `jointPrior_eq_compProd`: the regression form of the prior is the hierarchical form
  `μ_i ∼ log-N(0, s_μ²)`, `δ_i ∣ μ_i ∼ log-t_η(f(μ_i), σ²)`.
* `bind_gaussianReal_gammaMeasure_eq_residualPrior`: for an integer `η ≥ 1`, `t_η(0, σ²)` is the
  scale mixture
  `ε ∣ λ ∼ N(0, σ²/λ)`, `λ ∼ Gamma(η/2, η/2)`.
* `logb_div_eq_mean_add_residual`: the log₂ fold change of over-dispersion splits into a mean
  contribution and a residual change.
* `tailProb_zero_eq_one`, `signStatistic_eq_abs_sub`: at tolerance zero the two-sided tail
  probability carries no information, and the sign statistic compares the one-sided posterior
  probabilities.

Source: N. Eling, A. C. Richard, S. Richardson, J. C. Marioni, C. A. Vallejos, *Correcting the
mean-variance dependency for differential variability testing using single-cell RNA sequencing
data*, Cell Systems **7**(3) (2018), 284–294, STAR Methods, Equations 1–8, 16, 19, 20 and
33–35, https://doi.org/10.1016/j.cels.2018.06.011 (PMCID PMC6167088).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Real
open MathlibExt.Biology.Omics.HierarchicalCount (marginalLik poissonExposureLik)
open scoped NNReal ENNReal

namespace Domains.Biology.Omics.ResidualOverdispersion

/-! ### The Poisson–gamma hierarchy -/

/-- **Technical noise law of a cell.** For global technical noise `θ > 0` and cell scale factor
`s > 0`, the BASiCS technical random effect of a cell is `ν ∼ Gamma(1/θ, 1/(s θ))`, the gamma law
with shape `1/θ` and rate `1/(s θ)`; it has mean `s` and variance `θ s²`. The formula is total;
the model and the results below take `θ > 0` and `s > 0`, where both gamma parameters are
positive. -/
def technicalNoiseLaw (θ s : ℝ) : Measure ℝ := gammaMeasure θ⁻¹ (s * θ)⁻¹

/-- **The technical noise law is a probability law.** For `θ > 0` and `s > 0`, the gamma law
`Gamma(1/θ, 1/(s θ))` of the technical effect has total mass `1`. -/
theorem isProbabilityMeasure_technicalNoiseLaw {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s) :
    IsProbabilityMeasure (technicalNoiseLaw θ s) :=
  isProbabilityMeasure_gammaMeasure (inv_pos.2 hθ) (inv_pos.2 (mul_pos hs hθ))

/-- **Mean of the technical effect.** For `θ > 0` and `s > 0`, the technical effect
`ν ∼ Gamma(1/θ, 1/(s θ))` has mean `E[ν] = s`: the cell scale factor. -/
theorem integral_id_technicalNoiseLaw {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s) :
    ∫ x, x ∂technicalNoiseLaw θ s = s := by
  rw [technicalNoiseLaw, integral_id_gammaMeasure (inv_pos.2 hθ) (inv_pos.2 (mul_pos hs hθ))]
  field_simp

/-- **Variance of the technical effect.** For `θ > 0` and `s > 0`, the technical effect
`ν ∼ Gamma(1/θ, 1/(s θ))` has variance `Var(ν) = θ s²`, so `θ` is its squared coefficient of
variation. -/
theorem variance_technicalNoiseLaw {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s) :
    variance id (technicalNoiseLaw θ s) = θ * s ^ 2 := by
  rw [technicalNoiseLaw, variance_id_gammaMeasure (inv_pos.2 hθ) (inv_pos.2 (mul_pos hs hθ))]
  field_simp

/-- **Biological noise law of a gene.** For over-dispersion `δ > 0`, the BASiCS biological random
effect of a gene in a cell is `ρ ∼ Gamma(1/δ, 1/δ)`, the gamma law with shape and rate `1/δ`; it
has mean `1` and variance `δ`. The formula is total; the model and the results below take
`δ > 0`, where both gamma parameters are positive. -/
def biologicalNoiseLaw (δ : ℝ) : Measure ℝ := gammaMeasure δ⁻¹ δ⁻¹

/-- **The biological noise law is a probability law.** For `δ > 0`, the gamma law
`Gamma(1/δ, 1/δ)` of the biological effect has total mass `1`. -/
theorem isProbabilityMeasure_biologicalNoiseLaw {δ : ℝ} (hδ : 0 < δ) :
    IsProbabilityMeasure (biologicalNoiseLaw δ) :=
  isProbabilityMeasure_gammaMeasure (inv_pos.2 hδ) (inv_pos.2 hδ)

/-- **Mean of the biological effect.** For `δ > 0`, the biological effect
`ρ ∼ Gamma(1/δ, 1/δ)` has mean `E[ρ] = 1`. -/
theorem integral_id_biologicalNoiseLaw {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, x ∂biologicalNoiseLaw δ = 1 := by
  rw [biologicalNoiseLaw, integral_id_gammaMeasure (inv_pos.2 hδ) (inv_pos.2 hδ),
    div_self (inv_ne_zero hδ.ne')]

/-- **Over-dispersion is the variance of the biological effect.** For `δ > 0`, the biological
effect `ρ ∼ Gamma(1/δ, 1/δ)` has variance `Var(ρ) = δ`; as its mean is `1`, `δ` is its squared
coefficient of variation. -/
theorem variance_biologicalNoiseLaw {δ : ℝ} (hδ : 0 < δ) :
    variance id (biologicalNoiseLaw δ) = δ := by
  rw [biologicalNoiseLaw, variance_id_gammaMeasure (inv_pos.2 hδ) (inv_pos.2 hδ)]
  field_simp

/-- **Integrating out the biological effect gives a negative binomial likelihood.** For
over-dispersion `δ > 0`, a Poisson mean factor `c ≥ 0` (in BASiCS `c = φ_j ν_j μ_i`) and a count
`k`, the Poisson likelihood `P(k ∣ ρ) = e^{-c ρ} (c ρ)ᵏ / k!` integrated against
`ρ ∼ Gamma(1/δ, 1/δ)` is the negative binomial mass with size `1/δ` and mean `c`:
`∫ P(k ∣ ρ) dGamma(1/δ, 1/δ)(ρ) = NB(k; 1/δ, c)`. -/
theorem integral_biologicalNoiseLaw_poissonExposureLik {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (k : ℕ) :
    ∫ ρ, poissonExposureLik c k ρ ∂biologicalNoiseLaw δ = negBinomialReal δ⁻¹ c k := by
  change marginalLik δ⁻¹ δ⁻¹ c k = _
  rw [MathlibExt.Biology.Omics.HierarchicalCount.marginalLik_eq_negBinomialReal (inv_pos.2 hδ)
    (inv_pos.2 hδ) hc, mul_div_assoc, div_self (inv_ne_zero hδ.ne'), mul_one]

/-- **The conditional count law is the integrated Poisson law.** For cell normalization
`φ ≥ 0`, mean expression `μ ≥ 0`, technical effect `w ≥ 0` and over-dispersion `δ > 0`, the
negative binomial count law `countKernel (φ μ) (1/δ) w`, with size `1/δ` and mean `φ μ w`, gives
each count `k` the probability of `Poisson(φ w μ ρ)` averaged over `ρ ∼ Gamma(1/δ, 1/δ)`. -/
theorem countKernel_real_singleton_eq_integral {φ μ w δ : ℝ} (hφ : 0 ≤ φ) (hμ : 0 ≤ μ)
    (hw : 0 ≤ w) (hδ : 0 < δ) (k : ℕ) :
    (NBGammaOverdispersion.countKernel (φ * μ) δ⁻¹ w).real {k} =
      ∫ ρ, poissonExposureLik (φ * μ * w) k ρ ∂biologicalNoiseLaw δ := by
  have hc : 0 ≤ φ * μ := mul_nonneg hφ hμ
  rw [NBGammaOverdispersion.countKernel_apply hc hw,
    negBinomialMeasure_real_singleton (inv_pos.2 hδ) (mul_nonneg hc hw),
    integral_biologicalNoiseLaw_poissonExposureLik hδ (mul_nonneg hc hw)]

/-- **The BASiCS negative binomial likelihood.** For cell normalization `φ ≥ 0`, mean expression
`μ ≥ 0`, technical effect `w ≥ 0` and over-dispersion `δ > 0`, write `m = φ μ w`. The count law
after integrating out the biological effect gives count `k` the probability
`Γ(k + 1/δ) / (Γ(1/δ) k!) · ((1/δ) / (m + 1/δ))^{1/δ} · (m / (m + 1/δ))ᵏ`. -/
theorem countKernel_real_singleton_eq_gamma {φ μ w δ : ℝ} (hφ : 0 ≤ φ) (hμ : 0 ≤ μ)
    (hw : 0 ≤ w) (hδ : 0 < δ) (k : ℕ) :
    (NBGammaOverdispersion.countKernel (φ * μ) δ⁻¹ w).real {k} =
      Real.Gamma (k + δ⁻¹) / (Real.Gamma δ⁻¹ * (k.factorial : ℝ)) *
        (δ⁻¹ / (φ * μ * w + δ⁻¹)) ^ δ⁻¹ * (φ * μ * w / (φ * μ * w + δ⁻¹)) ^ k := by
  have hc : 0 ≤ φ * μ := mul_nonneg hφ hμ
  rw [NBGammaOverdispersion.countKernel_apply hc hw,
    negBinomialMeasure_real_singleton_eq_gamma (inv_pos.2 hδ) (mul_nonneg hc hw),
    Real.Gamma_nat_eq_factorial, add_comm δ⁻¹ (k : ℝ), add_comm δ⁻¹ (φ * μ * w),
    mul_comm ((k.factorial : ℕ) : ℝ)]

/-- **Over-dispersion is the excess variance beyond Poisson noise.** For cell normalization
`φ ≥ 0`, mean expression `μ ≥ 0`, technical effect `w ≥ 0` and over-dispersion `δ > 0`, the count
law given the technical effect has mean `m = φ μ w` and variance `m + δ m²`: the Poisson variance
`m` plus the biological excess `δ m²`. -/
theorem mean_variance_countKernel {φ μ w δ : ℝ} (hφ : 0 ≤ φ) (hμ : 0 ≤ μ) (hw : 0 ≤ w)
    (hδ : 0 < δ) :
    (∫ k : ℕ, (k : ℝ) ∂NBGammaOverdispersion.countKernel (φ * μ) δ⁻¹ w) = φ * μ * w ∧
      variance (fun k : ℕ => (k : ℝ)) (NBGammaOverdispersion.countKernel (φ * μ) δ⁻¹ w) =
        φ * μ * w + δ * (φ * μ * w) ^ 2 := by
  have hc : 0 ≤ φ * μ := mul_nonneg hφ hμ
  refine ⟨NBGammaOverdispersion.mean_countKernel hc (inv_pos.2 hδ) hw, ?_⟩
  rw [NBGammaOverdispersion.variance_countKernel hc (inv_pos.2 hδ) hw, div_inv_eq_mul, mul_comm _ δ]

/-! ### The mean–dispersion trend and residual over-dispersion -/

/-- **Gaussian radial basis function.** For a centre `m`, a width `h` and a point `x` of the
log-mean scale, `g(x) = exp(-½ ((x - m) / h)²)`. It takes values in `(0, 1]` and, for `h ≠ 0`,
equals `1` exactly at `x = m`; for `h = 0` division by zero gives `0`, so `g ≡ 1`. -/
def grbf (m h x : ℝ) : ℝ := exp (-(1 / 2) * ((x - m) / h) ^ 2)

/-- **Radial basis functions are positive.** For every centre `m`, width `h` and point `x`,
`exp(-½ ((x - m) / h)²) > 0`. -/
theorem grbf_pos (m h x : ℝ) : 0 < grbf m h x := exp_pos _

/-- **Radial basis functions are at most one.** For every centre `m`, width `h` and point `x`,
`exp(-½ ((x - m) / h)²) ≤ 1`. -/
theorem grbf_le_one (m h x : ℝ) : grbf m h x ≤ 1 := by
  rw [grbf, exp_le_one_iff]
  nlinarith [sq_nonneg ((x - m) / h)]

/-- **A radial basis function peaks exactly at its centre.** For a width `h ≠ 0`,
`exp(-½ ((x - m) / h)²) = 1` if and only if `x = m`. -/
theorem grbf_eq_one_iff {m h x : ℝ} (hh : h ≠ 0) : grbf m h x = 1 ↔ x = m := by
  rw [grbf, exp_eq_one_iff]
  constructor
  · intro H
    have hsq : ((x - m) / h) ^ 2 = 0 := by linarith
    have := div_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)
    rcases this with h1 | h1
    · linarith
    · exact absurd h1 hh
  · rintro rfl
    simp

/-- **Mean–dispersion trend.** For intercept `α₀`, slope `α₁`, `L` coefficients `β_l` and fixed
centres `m_l` and widths `h_l`, the trend on mean expression `μ > 0` is
`f(μ) = α₀ + α₁ log μ + ∑_{l=1}^{L} β_l exp(-½ ((log μ - m_l) / h_l)²)`: a linear term in `log μ`
plus `L` Gaussian radial basis functions of `log μ`. For `μ ≤ 0` it uses `Real.log`'s values
`log 0 = 0` and `log μ = log |μ|`. -/
def trend (α₀ α₁ : ℝ) {L : ℕ} (β m h : Fin L → ℝ) (μ : ℝ) : ℝ :=
  α₀ + α₁ * log μ + ∑ l, β l * grbf (m l) (h l) (log μ)

/-- **The trend is measurable.** For all coefficients, centres and widths, the trend
`μ ↦ α₀ + α₁ log μ + ∑_l β_l exp(-½ ((log μ - m_l) / h_l)²)` is a measurable function of `μ`. -/
theorem measurable_trend (α₀ α₁ : ℝ) {L : ℕ} (β m h : Fin L → ℝ) :
    Measurable (trend α₀ α₁ β m h) := by
  unfold trend grbf
  fun_prop

/-- **Without basis functions the trend is linear in the log mean.** With `L = 0` radial basis
functions, `f(μ) = α₀ + α₁ log μ`. -/
theorem trend_zero_basis (α₀ α₁ : ℝ) (β m h : Fin 0 → ℝ) (μ : ℝ) :
    trend α₀ α₁ β m h μ = α₀ + α₁ * log μ := by
  simp [trend]

/-- **Residual over-dispersion.** For a mean–dispersion trend `f`, mean expression `μ` and
over-dispersion `δ > 0`, the residual over-dispersion is `ε = log δ - f(μ)`, the departure of
`log δ` from the trend at the same mean, so that `log δ = f(μ) + ε`. For `δ ≤ 0` it uses
`Real.log`'s values `log 0 = 0` and `log δ = log |δ|`. -/
def residualOverdispersion (f : ℝ → ℝ) (μ δ : ℝ) : ℝ := log δ - f μ

/-- **Log over-dispersion is trend plus residual.** For every trend `f`, mean `μ` and `δ`,
`log δ = f(μ) + ε` with `ε = log δ - f(μ)` the residual over-dispersion. -/
theorem log_eq_add_residualOverdispersion (f : ℝ → ℝ) (μ δ : ℝ) :
    log δ = f μ + residualOverdispersion f μ δ := by
  rw [residualOverdispersion]
  ring

/-- **Over-dispersion from trend and residual.** For a trend `f`, mean `μ` and over-dispersion
`δ > 0`, `δ = exp(f(μ) + ε)` with `ε = log δ - f(μ)`. -/
theorem exp_add_residualOverdispersion (f : ℝ → ℝ) (μ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    exp (f μ + residualOverdispersion f μ δ) = δ := by
  rw [← log_eq_add_residualOverdispersion, exp_log hδ]

/-- **The residual recovers its value.** For a trend `f`, mean `μ` and real `e`, the
over-dispersion `δ = exp(f(μ) + e)` has residual over-dispersion `log δ - f(μ) = e`. -/
theorem residualOverdispersion_exp_add (f : ℝ → ℝ) (μ e : ℝ) :
    residualOverdispersion f μ (exp (f μ + e)) = e := by
  rw [residualOverdispersion, log_exp]
  ring

/-- **Positive residual means more variability than the trend.** For a trend `f`, mean `μ` and
over-dispersion `δ > 0`, the residual `log δ - f(μ)` is positive if and only if
`δ > exp(f(μ))`, the over-dispersion that the trend predicts at mean `μ`. -/
theorem residualOverdispersion_pos_iff (f : ℝ → ℝ) (μ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < residualOverdispersion f μ δ ↔ exp (f μ) < δ := by
  rw [residualOverdispersion, sub_pos, lt_log_iff_exp_lt hδ]

/-- **Negative residual means less variability than the trend.** For a trend `f`, mean `μ` and
over-dispersion `δ > 0`, the residual `log δ - f(μ)` is negative if and only if
`δ < exp(f(μ))`. -/
theorem residualOverdispersion_neg_iff (f : ℝ → ℝ) (μ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    residualOverdispersion f μ δ < 0 ↔ δ < exp (f μ) := by
  rw [residualOverdispersion, sub_neg, log_lt_iff_lt_exp hδ]

/-! ### The regression prior -/

/-- **Prior law of residual over-dispersion.** For a natural number `η` of degrees of freedom
(the argument of `studentTMeasure`; non-integer `η` is not covered) and scale parameter
`σ² ≥ 0`, `t_η(0, σ²)` is the law of `σ T` with `T` Student's `t` with `η` degrees of freedom:
the image of `studentTMeasure η` under `t ↦ √σ² t`. It is a probability law for an integer
`η ≥ 1` (the default is `η = 5`); for `η = 0` it is the zero measure, and for `σ² = 0` the point
mass at `0` when `η ≥ 1`. -/
def residualPrior (η : ℕ) (σsq : ℝ≥0) : Measure ℝ :=
  (studentTMeasure η).map fun t => √(σsq : ℝ) * t

instance sFinite_residualPrior (η : ℕ) (σsq : ℝ≥0) : SFinite (residualPrior η σsq) := by
  unfold residualPrior studentTMeasure
  infer_instance

/-- **The residual prior is a probability law.** For an integer number of degrees of freedom
`η ≥ 1` and every scale parameter `σ² ≥ 0`, `t_η(0, σ²)` has total mass `1`. -/
theorem isProbabilityMeasure_residualPrior {η : ℕ} (hη : 0 < η) (σsq : ℝ≥0) :
    IsProbabilityMeasure (residualPrior η σsq) := by
  have := isProbabilityMeasure_studentTMeasure hη
  unfold residualPrior
  infer_instance

/-- **Joint regression prior of mean and over-dispersion.** For a trend `f`,
log-variance `s_μ² ≥ 0`, a natural number `η` of degrees of freedom and scale `σ² ≥ 0`, the joint
prior of `(μ, δ)` is the law of `(μ, exp(f(μ) + ε))` for independent `μ ∼ log-N(0, s_μ²)` and
`ε ∼ t_η(0, σ²)`, so that `log δ = f(μ) + ε`. It is a probability law for an integer `η ≥ 1`. -/
def jointPrior (f : ℝ → ℝ) (sμsq : ℝ≥0) (η : ℕ) (σsq : ℝ≥0) : Measure (ℝ × ℝ) :=
  ((logNormalMeasure 0 sμsq).prod (residualPrior η σsq)).map fun p => (p.1, exp (f p.1 + p.2))

private lemma measurable_regression {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun p : ℝ × ℝ => (p.1, exp (f p.1 + p.2)) :=
  measurable_fst.prodMk (measurable_exp.comp ((hf.comp measurable_fst).add measurable_snd))

private lemma measurable_residual {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun q : ℝ × ℝ => residualOverdispersion f q.1 q.2 :=
  (measurable_log.comp measurable_snd).sub (hf.comp measurable_fst)

/-- **The joint prior is a probability law.** For an integer number of degrees of freedom
`η ≥ 1`, every trend `f` and all `s_μ², σ² ≥ 0`, the joint prior of mean and over-dispersion has
total mass `1`. -/
theorem isProbabilityMeasure_jointPrior (f : ℝ → ℝ) (sμsq : ℝ≥0) {η : ℕ} (hη : 0 < η)
    (σsq : ℝ≥0) : IsProbabilityMeasure (jointPrior f sμsq η σsq) := by
  have := isProbabilityMeasure_residualPrior hη σsq
  unfold jointPrior
  infer_instance

/-- **Residual over-dispersion removes the mean–variance confounding.** For a measurable trend
`f`, `s_μ² ≥ 0`, a natural number `η` of degrees of freedom and `σ² ≥ 0`, mapping the joint prior
of `(μ, δ)` by `(μ, δ) ↦ (μ, log δ - f(μ))` gives the product law
`log-N(0, s_μ²) ⊗ t_η(0, σ²)`: a priori the residual over-dispersion has law `t_η(0, σ²)`
whatever the mean expression. -/
theorem map_residualOverdispersion_jointPrior {f : ℝ → ℝ} (hf : Measurable f) (sμsq : ℝ≥0) (η : ℕ)
    (σsq : ℝ≥0) :
    (jointPrior f sμsq η σsq).map (fun q => (q.1, residualOverdispersion f q.1 q.2)) =
      (logNormalMeasure 0 sμsq).prod (residualPrior η σsq) := by
  rw [jointPrior, Measure.map_map (measurable_fst.prodMk (measurable_residual hf))
    (measurable_regression hf)]
  have hid : (fun q : ℝ × ℝ => (q.1, residualOverdispersion f q.1 q.2)) ∘
      (fun p : ℝ × ℝ => (p.1, exp (f p.1 + p.2))) = id := by
    funext p
    simp [residualOverdispersion_exp_add]
  rw [hid, Measure.map_id]

/-- **Residual over-dispersion is a priori independent of mean expression.** For a measurable
trend `f`, `s_μ² ≥ 0`, an integer number of degrees of freedom `η ≥ 1` and `σ² ≥ 0`, under the
joint prior of `(μ, δ)` the mean `μ` and the residual over-dispersion `log δ - f(μ)` are
independent, with laws `log-N(0, s_μ²)` and `t_η(0, σ²)`. -/
theorem indepFun_residualOverdispersion_jointPrior {f : ℝ → ℝ} (hf : Measurable f) (sμsq : ℝ≥0)
    {η : ℕ} (hη : 0 < η) (σsq : ℝ≥0) :
    IndepFun Prod.fst (fun q : ℝ × ℝ => residualOverdispersion f q.1 q.2)
        (jointPrior f sμsq η σsq) ∧
      (jointPrior f sμsq η σsq).map Prod.fst = logNormalMeasure 0 sμsq ∧
      (jointPrior f sμsq η σsq).map (fun q => residualOverdispersion f q.1 q.2) =
        residualPrior η σsq := by
  have := isProbabilityMeasure_residualPrior hη σsq
  have := isProbabilityMeasure_jointPrior f sμsq hη σsq
  have hF := measurable_fst.prodMk (measurable_residual hf)
  have hJ := map_residualOverdispersion_jointPrior hf sμsq η σsq
  have h1 : (jointPrior f sμsq η σsq).map Prod.fst = logNormalMeasure 0 sμsq := by
    rw [show (Prod.fst : ℝ × ℝ → ℝ) =
        Prod.fst ∘ fun q : ℝ × ℝ => (q.1, residualOverdispersion f q.1 q.2) from rfl,
      ← Measure.map_map measurable_fst hF, hJ, Measure.map_fst_prod, measure_univ, one_smul]
  have h2 : (jointPrior f sμsq η σsq).map (fun q => residualOverdispersion f q.1 q.2) =
      residualPrior η σsq := by
    rw [show (fun q : ℝ × ℝ => residualOverdispersion f q.1 q.2) =
        Prod.snd ∘ fun q : ℝ × ℝ => (q.1, residualOverdispersion f q.1 q.2) from rfl,
      ← Measure.map_map measurable_snd hF, hJ, Measure.map_snd_prod, measure_univ, one_smul]
  refine ⟨?_, h1, h2⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    (measurable_residual hf).aemeasurable, h1, h2]
  exact hJ

/-- **Conditional prior of over-dispersion given the mean.** For a trend `f`, a natural number
`η` of degrees of freedom and scale `σ² ≥ 0`, the kernel sends mean expression `μ` to the log-`t`
law `log-t_η(f(μ), σ²)`, the law of `exp(f(μ) + ε)` for `ε ∼ t_η(0, σ²)` (`logTKernel_apply`,
for measurable `f`). -/
def logTKernel (f : ℝ → ℝ) (η : ℕ) (σsq : ℝ≥0) : Kernel ℝ ℝ :=
  (Kernel.deterministic id measurable_id ×ₖ Kernel.const ℝ (residualPrior η σsq)).map
    fun p => exp (f p.1 + p.2)

instance isSFiniteKernel_logTKernel (f : ℝ → ℝ) (η : ℕ) (σsq : ℝ≥0) :
    IsSFiniteKernel (logTKernel f η σsq) := by
  unfold logTKernel
  infer_instance

/-- **The log-`t` kernel at a mean.** For a measurable trend `f`, a natural number `η` of degrees
of freedom, scale `σ² ≥ 0` and mean expression `μ`, the conditional prior of over-dispersion is
the image of `t_η(0, σ²)` under `ε ↦ exp(f(μ) + ε)`. -/
theorem logTKernel_apply {f : ℝ → ℝ} (hf : Measurable f) (η : ℕ) (σsq : ℝ≥0) (μ : ℝ) :
    logTKernel f η σsq μ = (residualPrior η σsq).map fun e => exp (f μ + e) := by
  have hg : Measurable fun p : ℝ × ℝ => exp (f p.1 + p.2) :=
    measurable_exp.comp ((hf.comp measurable_fst).add measurable_snd)
  rw [logTKernel, Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hg measurable_prodMk_left]
  rfl

/-- **Regression prior as a hierarchical prior.** For a measurable trend `f`, `s_μ² ≥ 0`, a
natural number `η` of degrees of freedom and `σ² ≥ 0`, the joint prior of `(μ, δ)` built from
`log δ = f(μ) + ε` with independent `μ ∼ log-N(0, s_μ²)` and `ε ∼ t_η(0, σ²)` equals the
composition `μ ∼ log-N(0, s_μ²)`, `δ ∣ μ ∼ log-t_η(f(μ), σ²)`. -/
theorem jointPrior_eq_compProd {f : ℝ → ℝ} (hf : Measurable f) (sμsq : ℝ≥0) (η : ℕ)
    (σsq : ℝ≥0) :
    jointPrior f sμsq η σsq = logNormalMeasure 0 sμsq ⊗ₘ logTKernel f η σsq := by
  ext s hs
  rw [Measure.compProd_apply hs, jointPrior, Measure.map_apply (measurable_regression hf) hs,
    Measure.prod_apply ((measurable_regression hf) hs)]
  refine lintegral_congr fun μ => ?_
  have he : Measurable fun e : ℝ => exp (f μ + e) := by fun_prop
  rw [logTKernel_apply hf, Measure.map_apply he (measurable_prodMk_left hs)]
  rfl

/-- **Means and over-dispersions are positive under the joint prior.** For a measurable trend
`f`, `s_μ² ≥ 0`, a natural number `η` of degrees of freedom and `σ² ≥ 0`, almost every draw
`(μ, δ)` of the joint prior has `μ > 0` and `δ > 0`. -/
theorem ae_pos_jointPrior {f : ℝ → ℝ} (hf : Measurable f) (sμsq : ℝ≥0) (η : ℕ) (σsq : ℝ≥0) :
    ∀ᵐ q ∂jointPrior f sμsq η σsq, 0 < q.1 ∧ 0 < q.2 := by
  have hμ : ∀ᵐ x ∂logNormalMeasure 0 sμsq, 0 < x := by
    rw [ae_iff]
    have : {x : ℝ | ¬0 < x} = Set.Iic 0 := by
      ext x
      simp
    rw [this, logNormalMeasure_Iic_zero]
  have hm : MeasurableSet {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  rw [jointPrior, ae_map_iff (measurable_regression hf).aemeasurable hm]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ] with p hp
  exact ⟨hp, exp_pos _⟩

/-- **Student's law as a scale mixture of Gaussians.** For an integer number of degrees of
freedom `η ≥ 1` and scale `σ² ≥ 0`, drawing a precision `λ ∼ Gamma(η/2, η/2)` (shape, rate) and
then `ε ∣ λ ∼ N(0, σ²/λ)` gives `ε ∼ t_η(0, σ²)`. Off the support (`λ ≤ 0`) the variance `σ²/λ`
is read as `0`, which concerns a null set. -/
theorem bind_gaussianReal_gammaMeasure_eq_residualPrior {η : ℕ} (hη : 0 < η) (σsq : ℝ≥0) :
    (gammaMeasure ((η : ℝ) / 2) ((η : ℝ) / 2)).bind
        (fun w => gaussianReal 0 (σsq / w.toNNReal)) = residualPrior η σsq := by
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  have := isProbabilityMeasure_chiSquareMeasure hη
  have hratio : ((gaussianReal 0 1).prod (chiSquareMeasure η)).map
      (fun p : ℝ × ℝ => p.1 / √(p.2 / η)) = studentTMeasure η := by
    refine map_div_sqrt_chiSquare_eq_studentT hη ⟨measurable_fst.aemeasurable, ?_⟩
      ⟨measurable_snd.aemeasurable, ?_⟩ ?_
    · rw [Measure.map_fst_prod, measure_univ, one_smul]
    · rw [Measure.map_snd_prod, measure_univ, one_smul]
    · rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ,
        measure_univ, one_smul, one_smul]
      exact Measure.map_id
  have hres : residualPrior η σsq = ((gaussianReal 0 1).prod (chiSquareMeasure η)).map
      (fun p : ℝ × ℝ => √(σsq : ℝ) * (p.1 / √(p.2 / η))) := by
    rw [residualPrior, ← hratio, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hkm : Measurable fun w : ℝ => gaussianReal 0 (σsq / w.toNNReal) :=
    measurable_gaussianReal.comp
      (measurable_const.prodMk (measurable_const.div measurable_real_toNNReal))
  have hgam : gammaMeasure ((η : ℝ) / 2) ((η : ℝ) / 2) =
      (chiSquareMeasure η).map fun v => (η : ℝ)⁻¹ * v := by
    rw [chiSquareMeasure, gammaMeasure_map_const_mul (by positivity) (by norm_num)
      (inv_pos.2 hη')]
    congr 1
    field_simp
  have key (v : ℝ) : (gaussianReal 0 1).map (fun z => √(σsq : ℝ) * (z / √(v / η))) =
      gaussianReal 0 (σsq / ((η : ℝ)⁻¹ * v).toNNReal) := by
    have hfun : (fun z : ℝ => √(σsq : ℝ) * (z / √(v / η))) =
        fun z => (√(σsq : ℝ) / √(v / η)) * z := by
      funext z
      ring
    rw [hfun, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_mk, NNReal.coe_div, Real.coe_toNNReal', div_pow,
      Real.sq_sqrt (NNReal.coe_nonneg σsq)]
    rcases le_or_gt v 0 with hv | hv
    · have h1 : v / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg hv hη'.le
      rw [Real.sqrt_eq_zero'.2 h1, max_eq_right (by rw [← div_eq_inv_mul]; exact h1)]
      simp
    · have h1 : 0 ≤ v / η := by positivity
      rw [Real.sq_sqrt h1, max_eq_left (by positivity)]
      ring
  ext s hs
  have hks : Measurable fun w : ℝ => gaussianReal 0 (σsq / w.toNNReal) s :=
    (Measure.measurable_coe hs).comp hkm
  rw [hgam, Measure.bind_apply hs hkm.aemeasurable, lintegral_map hks (by fun_prop), hres,
    Measure.map_apply (by fun_prop) hs, Measure.prod_apply_symm ((by fun_prop : Measurable
      (fun p : ℝ × ℝ => √(σsq : ℝ) * (p.1 / √(p.2 / η)))) hs)]
  refine lintegral_congr fun v => ?_
  rw [← key v, Measure.map_apply (by fun_prop) hs]
  rfl

/-- **Conjugate update of the mixing precision.** For an integer number of degrees of freedom
`η ≥ 1`, scale `σ² > 0`, a residual value `e` and a precision `λ > 0`, the density of
`N(0, σ²/λ)` at `e` times the `Gamma(η/2, η/2)` density at `λ` equals `c(e)` times the
`Gamma((η + 1)/2, (η + e²/σ²)/2)` density at `λ` (shape, rate), with
`c(e) = Γ((η + 1)/2) / (√(η π σ²) Γ(η/2)) · (1 + e²/(η σ²))^{-(η+1)/2}` free of `λ`. This is a
pointwise identity of densities at each `λ > 0`: as a function of `λ`, the Gaussian likelihood
of `e` times the gamma prior density is proportional to the
`Gamma((η + 1)/2, (η + e²/σ²)/2)` density, the conjugate form of the update of `λ` given `e`;
no conditional law is formed as a measure here. -/
theorem gaussianPDFReal_mul_gammaPDFReal {η : ℕ} (hη : 0 < η) {σsq : ℝ≥0} (hσ : 0 < σsq)
    (e : ℝ) {w : ℝ} (hw : 0 < w) :
    gaussianPDFReal 0 (σsq / w.toNNReal) e * gammaPDFReal ((η : ℝ) / 2) ((η : ℝ) / 2) w =
      Real.Gamma (((η : ℝ) + 1) / 2) / (√(η * π * σsq) * Real.Gamma ((η : ℝ) / 2)) *
          (1 + e ^ 2 / (η * σsq)) ^ (-(((η : ℝ) + 1) / 2)) *
        gammaPDFReal (((η : ℝ) + 1) / 2) (((η : ℝ) + e ^ 2 / σsq) / 2) w := by
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  have hσ' : (0 : ℝ) < σsq := hσ
  have hv : ((σsq / w.toNNReal : ℝ≥0) : ℝ) = σsq / w := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ hw.le]
  simp only [gammaPDFReal, hw.le, ↓reduceIte, gaussianPDFReal, sub_zero, hv]
  have hL : 0 < 1 + e ^ 2 / (η * σsq) := by positivity
  have hexp : exp (-e ^ 2 / (2 * (σsq / w))) * exp (-((η : ℝ) / 2 * w)) =
      exp (-(((η : ℝ) + e ^ 2 / σsq) / 2 * w)) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  have hpow : w ^ ((η : ℝ) / 2 - 1) * (√(2 * π * (σsq / w)))⁻¹ =
      w ^ (((η : ℝ) + 1) / 2 - 1) / √(2 * π * σsq) := by
    rw [show 2 * π * ((σsq : ℝ) / w) = 2 * π * σsq / w by ring, sqrt_div (by positivity),
      inv_div, sqrt_eq_rpow w, mul_div_assoc', ← rpow_add hw]
    congr 2
    ring
  have hb : (((η : ℝ) + e ^ 2 / σsq) / 2) ^ (((η : ℝ) + 1) / 2) =
      ((η : ℝ) / 2) ^ ((η : ℝ) / 2) * √((η : ℝ) / 2) *
        (1 + e ^ 2 / (η * σsq)) ^ (((η : ℝ) + 1) / 2) := by
    rw [show ((η : ℝ) + e ^ 2 / σsq) / 2 = (η : ℝ) / 2 * (1 + e ^ 2 / (η * σsq)) by
      field_simp, mul_rpow (by positivity) hL.le, sqrt_eq_rpow, ← rpow_add (by positivity)]
    congr 2
    ring
  have hneg : (1 + e ^ 2 / (η * σsq)) ^ (-(((η : ℝ) + 1) / 2)) =
      ((1 + e ^ 2 / (η * σsq)) ^ (((η : ℝ) + 1) / 2))⁻¹ := rpow_neg hL.le _
  have hsq : √((η : ℝ) * π * σsq) = √((η : ℝ) / 2) * √(2 * π * σsq) := by
    rw [← sqrt_mul (by positivity)]
    congr 1
    ring
  have hG1 : 0 < Real.Gamma (((η : ℝ) + 1) / 2) := Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma ((η : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  have hLs : 0 < (1 + e ^ 2 / (η * σsq)) ^ (((η : ℝ) + 1) / 2) := rpow_pos_of_pos hL _
  have hs1 : 0 < √((η : ℝ) / 2) := sqrt_pos.2 (by positivity)
  have hs2 : 0 < √(2 * π * (σsq : ℝ)) := sqrt_pos.2 (by positivity)
  calc _ = ((η : ℝ) / 2) ^ ((η : ℝ) / 2) / Real.Gamma ((η : ℝ) / 2) *
        (w ^ ((η : ℝ) / 2 - 1) * (√(2 * π * (σsq / w)))⁻¹) *
        (exp (-e ^ 2 / (2 * (σsq / w))) * exp (-((η : ℝ) / 2 * w))) := by ring
    _ = _ := by
      rw [hexp, hpow, hb, hneg, hsq]
      field_simp

/-! ### Hyperpriors of the trend -/

/-- **Prior of the trend variance.** For shape `a > 0` and scale `b > 0`,
`σ² ∼ Inv-Gamma(a, b)` is the law of `1/X` for `X ∼ Gamma(a, b)` with shape `a` and rate `b`.
The formula is total; the results below take `a > 0` and `b > 0` where they need a probability
law. -/
def varianceHyperprior (a b : ℝ) : Measure ℝ := (gammaMeasure a b).map fun x => x⁻¹

/-- **The variance prior is a probability law.** For shape `a > 0` and scale `b > 0`,
`Inv-Gamma(a, b)` has total mass `1`. -/
theorem isProbabilityMeasure_varianceHyperprior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (varianceHyperprior a b) := by
  have := isProbabilityMeasure_gammaMeasure ha hb
  unfold varianceHyperprior
  infer_instance

/-- **The trend variance is positive.** For all real `a` and `b`, almost every draw of
`Inv-Gamma(a, b)` is positive. -/
theorem ae_pos_varianceHyperprior (a b : ℝ) : ∀ᵐ x ∂varianceHyperprior a b, 0 < x := by
  have hac : gammaMeasure a b ≪ volume := withDensity_absolutelyContinuous _ _
  have hpos : ∀ᵐ x ∂gammaMeasure a b, 0 < x := by
    filter_upwards [ae_nonneg_gammaMeasure a b, hac.ae_le (Measure.ae_ne volume 0)] with x h0 h1
    exact lt_of_le_of_ne h0 (Ne.symm h1)
  have hm : MeasurableSet {x : ℝ | 0 < x} := measurableSet_lt measurable_const measurable_id
  have hinv : Measurable fun x : ℝ => x⁻¹ := measurable_inv
  rw [varianceHyperprior, ae_map_iff hinv.aemeasurable hm]
  filter_upwards [hpos] with x hx
  exact inv_pos.2 hx

/-- **Prior of the trend coefficients given the variance.** For a prior mean `m_β` and a prior
covariance matrix `V_β` of the `L` coefficients `β = (β_1, …, β_L)`, the kernel sends the trend
variance `σ²` to `β ∣ σ² ∼ N(m_β, σ² V_β)`, a multivariate Gaussian on `ℝ^L`. When `σ² V_β` is
not positive semidefinite (as for `σ² < 0` and `V_β ≠ 0`), `multivariateGaussian` is the point
mass at `m_β`. -/
def coefficientKernel {L : ℕ} (mβ : EuclideanSpace ℝ (Fin L)) (Vβ : Matrix (Fin L) (Fin L) ℝ) :
    Kernel ℝ (EuclideanSpace ℝ (Fin L)) where
  toFun σsq := multivariateGaussian mβ (σsq • Vβ)
  measurable' := measurable_multivariateGaussian.comp
    (measurable_const.prodMk (continuous_id.smul continuous_const).measurable)

instance isMarkovKernel_coefficientKernel {L : ℕ} (mβ : EuclideanSpace ℝ (Fin L))
    (Vβ : Matrix (Fin L) (Fin L) ℝ) : IsMarkovKernel (coefficientKernel mβ Vβ) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ _))⟩

/-- **Conditional moments of the trend coefficients.** For a prior mean `m_β`, a positive
semidefinite prior covariance matrix `V_β` and a trend variance `σ² ≥ 0`, the coefficients
`β ∣ σ² ∼ N(m_β, σ² V_β)` have mean `m_β` and covariances `Cov(β_l, β_k) = σ² (V_β)_{lk}`. -/
theorem integral_covariance_coefficientKernel {L : ℕ} (mβ : EuclideanSpace ℝ (Fin L))
    {Vβ : Matrix (Fin L) (Fin L) ℝ} (hV : Vβ.PosSemidef) {σsq : ℝ} (hσ : 0 ≤ σsq) :
    (∫ x, x ∂coefficientKernel mβ Vβ σsq) = mβ ∧
      ∀ l k, cov[fun x => x l, fun x => x k; coefficientKernel mβ Vβ σsq] = σsq * Vβ l k :=
  ⟨integral_id_multivariateGaussian, fun l k =>
    covariance_eval_multivariateGaussian (hV.smul hσ) l k⟩

/-- **Hyperprior of the trend.** For inverse-gamma shape `a`, scale `b`, prior mean `m_β` and
prior covariance `V_β`, the joint prior of `(σ², β)` is `σ² ∼ Inv-Gamma(a, b)` and
`β ∣ σ² ∼ N(m_β, σ² V_β)`. It is a probability law for `a, b > 0`. -/
def trendHyperprior (a b : ℝ) {L : ℕ} (mβ : EuclideanSpace ℝ (Fin L))
    (Vβ : Matrix (Fin L) (Fin L) ℝ) : Measure (ℝ × EuclideanSpace ℝ (Fin L)) :=
  varianceHyperprior a b ⊗ₘ coefficientKernel mβ Vβ

/-- **The trend hyperprior is a probability law with an inverse-gamma variance.** For shape
`a > 0`, scale `b > 0`, prior mean `m_β` and prior covariance `V_β`, the joint prior of
`(σ², β)` has total mass `1` and its `σ²`-marginal is `Inv-Gamma(a, b)`. -/
theorem isProbabilityMeasure_trendHyperprior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {L : ℕ}
    (mβ : EuclideanSpace ℝ (Fin L)) (Vβ : Matrix (Fin L) (Fin L) ℝ) :
    IsProbabilityMeasure (trendHyperprior a b mβ Vβ) ∧
      (trendHyperprior a b mβ Vβ).fst = varianceHyperprior a b := by
  have := isProbabilityMeasure_varianceHyperprior ha hb
  refine ⟨?_, Measure.fst_compProd _ _⟩
  unfold trendHyperprior
  infer_instance

/-! ### Decomposition of the over-dispersion change -/

/-- **Mean and residual contributions to an over-dispersion change.** For over-dispersions
`δ_A, δ_B > 0` of one gene in populations `A` and `B`, with trends `f_A`, `f_B` and means
`μ_A`, `μ_B`, write `ε_A = log δ_A - f_A(μ_A)` and `ε_B = log δ_B - f_B(μ_B)`. Then
`log₂(δ_A / δ_B) = log₂(e) · [(f_A(μ_A) - f_B(μ_B)) + (ε_A - ε_B)]`: a mean contribution plus
the residual change. -/
theorem logb_div_eq_mean_add_residual (fA fB : ℝ → ℝ) (μA μB : ℝ) {δA δB : ℝ} (hA : 0 < δA)
    (hB : 0 < δB) :
    logb 2 (δA / δB) =
      logb 2 (exp 1) * ((fA μA - fB μB) +
        (residualOverdispersion fA μA δA - residualOverdispersion fB μB δB)) := by
  rw [logb, logb, log_exp, log_div hA.ne' hB.ne', residualOverdispersion, residualOverdispersion]
  ring

/-- **At equal mean contributions the residual change is the over-dispersion change.** For
over-dispersions `δ_A, δ_B > 0`, trends `f_A`, `f_B` and means `μ_A`, `μ_B` with
`f_A(μ_A) = f_B(μ_B)`, `log₂(δ_A / δ_B) = log₂(e) · (ε_A - ε_B)`, where
`ε_A = log δ_A - f_A(μ_A)` and `ε_B = log δ_B - f_B(μ_B)`. -/
theorem logb_div_eq_residual_change (fA fB : ℝ → ℝ) {μA μB δA δB : ℝ} (hA : 0 < δA)
    (hB : 0 < δB) (hf : fA μA = fB μB) :
    logb 2 (δA / δB) =
      logb 2 (exp 1) * (residualOverdispersion fA μA δA - residualOverdispersion fB μB δB) := by
  rw [logb_div_eq_mean_add_residual fA fB μA μB hA hB, hf, sub_self, zero_add]

/-! ### Posterior summaries of the residual change -/

/-- **Two-sided tail probability of the residual change.** For a law `Q` of the pair
`(ε^A, ε^B)` of residual over-dispersions of one gene in populations `A` and `B` (in BASiCS
their joint posterior given the data) and a tolerance `ψ₀`, the probability
`Q(|ε^A - ε^B| > ψ₀)`, as a real number. -/
def tailProb (Q : Measure (ℝ × ℝ)) (ψ₀ : ℝ) : ℝ := Q.real {p | ψ₀ < |p.1 - p.2|}

/-- **One-sided probability of an increase.** For a law `Q` of the pair `(ε^A, ε^B)` of residual
over-dispersions, `π = Q(ε^A - ε^B > 0)`, as a real number. -/
def upProb (Q : Measure (ℝ × ℝ)) : ℝ := Q.real {p | 0 < p.1 - p.2}

/-- **Sign statistic of the residual change.** For a law `Q` of the pair `(ε^A, ε^B)` of residual
over-dispersions and `π = Q(ε^A - ε^B > 0)`, the statistic `2 max{π, 1 - π} - 1`, the score of
the zero-tolerance differential variability test. -/
def signStatistic (Q : Measure (ℝ × ℝ)) : ℝ := 2 * max (upProb Q) (1 - upProb Q) - 1

private lemma measurableSet_tail (ψ₀ : ℝ) : MeasurableSet {p : ℝ × ℝ | ψ₀ < |p.1 - p.2|} :=
  measurableSet_lt measurable_const (by fun_prop)

private lemma measurableSet_ties : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
  measurableSet_eq_fun measurable_fst measurable_snd

/-- **At tolerance zero the tail probability misses only ties.** For a probability law `Q` of
`(ε^A, ε^B)`, `Q(|ε^A - ε^B| > 0) = 1 - Q(ε^A = ε^B)`. -/
theorem tailProb_zero (Q : Measure (ℝ × ℝ)) [IsProbabilityMeasure Q] :
    tailProb Q 0 = 1 - Q.real {p | p.1 = p.2} := by
  have hset : {p : ℝ × ℝ | 0 < |p.1 - p.2|} = {p : ℝ × ℝ | p.1 = p.2}ᶜ := by
    ext p
    simp [abs_pos, sub_eq_zero]
  rw [tailProb, hset, measureReal_compl measurableSet_ties, probReal_univ]

/-- **At tolerance zero the tail probability is identically one.** For a probability law `Q` of
`(ε^A, ε^B)` that gives no mass to ties, `Q(ε^A = ε^B) = 0`, the probability
`Q(|ε^A - ε^B| > 0)` equals `1`, whatever the data behind `Q`. -/
theorem tailProb_zero_eq_one (Q : Measure (ℝ × ℝ)) [IsProbabilityMeasure Q]
    (hQ : Q {p | p.1 = p.2} = 0) : tailProb Q 0 = 1 := by
  rw [tailProb_zero, measureReal_def, hQ, ENNReal.toReal_zero, sub_zero]

/-- **The zero-tolerance tail rule calls every gene.** For a probability law `Q` of
`(ε^A, ε^B)` with `Q(ε^A = ε^B) = 0` and any threshold `α_R < 1`,
`Q(|ε^A - ε^B| > 0) > α_R`: the two-sided tail rule at tolerance zero cannot tell genes apart. -/
theorem lt_tailProb_zero (Q : Measure (ℝ × ℝ)) [IsProbabilityMeasure Q]
    (hQ : Q {p | p.1 = p.2} = 0) {αR : ℝ} (hα : αR < 1) : αR < tailProb Q 0 := by
  rw [tailProb_zero_eq_one Q hQ]
  exact hα

/-- **Absolutely continuous laws have no ties.** A law `Q` of `(ε^A, ε^B)` that is absolutely
continuous with respect to Lebesgue measure on `ℝ²` gives the diagonal `ε^A = ε^B` mass `0`. -/
theorem measure_ties_eq_zero (Q : Measure (ℝ × ℝ)) (hQ : Q ≪ volume) :
    Q {p | p.1 = p.2} = 0 := by
  refine hQ ?_
  rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_ties]
  have hsec (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
    ext y
    simp [eq_comm]
  simp [hsec]

/-- **Tail probabilities decrease with the tolerance.** For a finite law `Q` of `(ε^A, ε^B)`,
`ψ₀ ↦ Q(|ε^A - ε^B| > ψ₀)` is antitone. -/
theorem tailProb_antitone (Q : Measure (ℝ × ℝ)) [IsFiniteMeasure Q] : Antitone (tailProb Q) :=
  fun _ _ hab => measureReal_mono fun _ hp => lt_of_le_of_lt hab hp

/-- **The tail probability splits by sign.** For a finite law `Q` of `(ε^A, ε^B)` and a tolerance
`ψ₀ ≥ 0`, `Q(|ε^A - ε^B| > ψ₀) = Q(ε^A - ε^B > ψ₀) + Q(ε^A - ε^B < -ψ₀)`. -/
theorem tailProb_eq_add (Q : Measure (ℝ × ℝ)) [IsFiniteMeasure Q] {ψ₀ : ℝ} (hψ : 0 ≤ ψ₀) :
    tailProb Q ψ₀ = Q.real {p | ψ₀ < p.1 - p.2} + Q.real {p | p.1 - p.2 < -ψ₀} := by
  have hset : {p : ℝ × ℝ | ψ₀ < |p.1 - p.2|} =
      {p : ℝ × ℝ | ψ₀ < p.1 - p.2} ∪ {p : ℝ × ℝ | p.1 - p.2 < -ψ₀} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs, lt_neg]
  have hdisj : Disjoint {p : ℝ × ℝ | ψ₀ < p.1 - p.2} {p : ℝ × ℝ | p.1 - p.2 < -ψ₀} := by
    rw [Set.disjoint_left]
    intro p h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    linarith
  rw [tailProb, hset, measureReal_union hdisj (measurableSet_lt (by fun_prop) measurable_const)]

/-- **Tail probabilities lie in the unit interval.** For a probability law `Q` of `(ε^A, ε^B)`
and every tolerance `ψ₀`, `0 ≤ Q(|ε^A - ε^B| > ψ₀) ≤ 1`. -/
theorem tailProb_mem_Icc (Q : Measure (ℝ × ℝ)) [IsProbabilityMeasure Q] (ψ₀ : ℝ) :
    tailProb Q ψ₀ ∈ Set.Icc 0 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- **The sign statistic is a distance from one half.** For every law `Q` of `(ε^A, ε^B)` and
`π = Q(ε^A - ε^B > 0)`, `2 max{π, 1 - π} - 1 = |2π - 1|`. -/
theorem signStatistic_eq_abs (Q : Measure (ℝ × ℝ)) :
    signStatistic Q = |2 * upProb Q - 1| := by
  rw [signStatistic]
  rcases le_total (upProb Q) (1 - upProb Q) with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]

/-- **The sign statistic lies in the unit interval.** For a probability law `Q` of
`(ε^A, ε^B)`, `0 ≤ 2 max{π, 1 - π} - 1 ≤ 1` with `π = Q(ε^A - ε^B > 0)`. -/
theorem signStatistic_mem_Icc (Q : Measure (ℝ × ℝ)) [IsProbabilityMeasure Q] :
    signStatistic Q ∈ Set.Icc 0 1 := by
  rw [signStatistic_eq_abs]
  have h0 : 0 ≤ upProb Q := measureReal_nonneg
  have h1 : upProb Q ≤ 1 := measureReal_le_one
  exact ⟨abs_nonneg _, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **Without ties the sign statistic compares the one-sided probabilities.** For a probability
law `Q` of `(ε^A, ε^B)` with `Q(ε^A = ε^B) = 0`,
`2 max{π, 1 - π} - 1 = |Q(ε^A - ε^B > 0) - Q(ε^A - ε^B < 0)|` with `π = Q(ε^A - ε^B > 0)`. -/
theorem signStatistic_eq_abs_sub (Q : Measure (ℝ × ℝ)) [IsProbabilityMeasure Q]
    (hQ : Q {p | p.1 = p.2} = 0) :
    signStatistic Q = |upProb Q - Q.real {p | p.1 - p.2 < 0}| := by
  have hle : {p : ℝ × ℝ | 0 < p.1 - p.2}ᶜ =
      {p : ℝ × ℝ | p.1 - p.2 < 0} ∪ {p : ℝ × ℝ | p.1 = p.2} := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, not_lt]
    constructor
    · intro h
      rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.1 h)
    · rintro (h | h)
      · exact h.le
      · rw [h, sub_self]
  have hdisj : Disjoint {p : ℝ × ℝ | p.1 - p.2 < 0} {p : ℝ × ℝ | p.1 = p.2} := by
    rw [Set.disjoint_left]
    intro p h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h2, sub_self] at h1
    exact lt_irrefl 0 h1
  have hsum : 1 - upProb Q = Q.real {p | p.1 - p.2 < 0} := by
    have := measureReal_compl (μ := Q)
      (measurableSet_lt measurable_const (by fun_prop) : MeasurableSet {p : ℝ × ℝ | 0 < p.1 - p.2})
    rw [hle, measureReal_union hdisj measurableSet_ties, probReal_univ, measureReal_def Q
      {p | p.1 = p.2}, hQ, ENNReal.toReal_zero, add_zero] at this
    rw [upProb, ← this]
  rw [signStatistic_eq_abs, ← hsum]
  ring_nf

/-- **The zero-tolerance rule in terms of `π`.** For every law `Q` of `(ε^A, ε^B)`, threshold
`α_R` and `π = Q(ε^A - ε^B > 0)`, `2 max{π, 1 - π} - 1 > α_R` if and only if
`π > (1 + α_R)/2` or `π < (1 - α_R)/2`. -/
theorem lt_signStatistic_iff (Q : Measure (ℝ × ℝ)) (αR : ℝ) :
    αR < signStatistic Q ↔ (1 + αR) / 2 < upProb Q ∨ upProb Q < (1 - αR) / 2 := by
  rw [signStatistic_eq_abs, lt_abs]
  constructor
  · rintro (h | h)
    · left
      linarith
    · right
      linarith
  · rintro (h | h)
    · left
      linarith
    · right
      linarith

end Domains.Biology.Omics.ResidualOverdispersion
