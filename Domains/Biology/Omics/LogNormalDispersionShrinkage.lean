/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.HierarchicalCount
public import MathlibExt.Probability.Distributions.LogNormal

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import MathlibExt.Probability.Distributions.Gamma
import MathlibExt.Probability.Distributions.GammaMoments

/-!
# Log-normal empirical Bayes shrinkage of negative binomial dispersion

Wu, Wang and Wu (2013) model the read count `Y_{gi}` of gene `g` in sample `i` by the hierarchy

`Y_{gi} ∣ θ_{gi} ~ Poisson(s_i θ_{gi})`, `θ_{gi} ~ Gamma(mean μ_{g,k(i)}, dispersion φ_g)`,
`φ_g ~ log-normal(m₀, τ²)`,

where the Gamma law has shape `1 / φ_g`, `k(i)` is the group of sample `i` and `s_i > 0` a known
normalizing factor. Given the means, the conditional posterior of `φ_g` is proportional to the
negative binomial likelihood times the log-normal prior density, their Eq. (4.1); an estimate
`φ̃_g` is a mode of it after the group means are replaced by plug-in estimates. This file states
that procedure for fixed data and proves the results listed below about it.

Negative binomial laws are `ProbabilityTheory.negBinomialReal θ ν` with size `θ = 1 / φ` and
mean `ν`; the log-normal prior density is `ProbabilityTheory.logNormalPDFReal m₀ τ²`, the density
of `ProbabilityTheory.logNormalMeasure m₀ τ²` on the original scale of `φ`, including the
Jacobian factor `1 / φ`.

## Main definitions

* `nbLikelihood y ν φ`: `∏ᵢ NB(yᵢ; size 1 / φ, mean νᵢ)`.
* `logPosteriorKernel m₀ τ² y ν φ`: `log` of likelihood times prior density.
* `dispersionObjective m₀ τ² y ν φ`: the right side of Eq. (4.1) without its constant,
  `∑ᵢ [log Γ(yᵢ + 1/φ) - log Γ(1/φ) - (yᵢ + 1/φ) log(1 + νᵢ φ) + yᵢ log φ]
  - (log φ - m₀)² / (2 τ²) - log φ`.
* `unnormalizedPosterior m₀ τ² y ν`: the prior reweighted by the likelihood.
* `groupMeanHat`, `nuHat`: the plug-in means `μ̂_{g,k} = (1 / n_k) ∑_{k(i) = k} yᵢ / sᵢ` and
  `ν̂ᵢ = sᵢ μ̂_{g,k(i)}`.
* `IsDispersionShrinkageEstimate m₀ τ² y ν φ`: `φ > 0` maximizes `dispersionObjective`.
* `crudeZ`, `crudeDispersion`: the method-of-moments ingredients `zᵢ = (yᵢ² - yᵢ) / sᵢ²` and
  `φ̂ = ∑ᵢ zᵢ / ∑ᵢ μ̂²_{k(i)} - 1`.
* `tauSqHat iqr S̄² c₀ = max ((iqr / 1.349)² - S̄², c₀)`.
* `waldVarHat`, `waldStat`: the plug-in variance of a group mean and the two-group Wald statistic.

## Main results

* `negBinomialReal_inv_eq_gamma`, `variance_negBinomialReal_inv`: the negative binomial mass in
  the dispersion form of the source, and its variance `ν + φ ν²`.
* `gammaMeanDispersion_integral_id`, `gammaMeanDispersion_sqCV`,
  `marginalLik_meanDispersion`: the Gamma law with mean `μ` and dispersion `φ` has squared
  coefficient of variation `φ`, and mixing `Poisson(s θ)` over it gives `NB(1 / φ, μ s)`.
* `logPosteriorKernel_eq`: **Eq. (4.1).** For `φ > 0`,
  `log (likelihood · prior density) = dispersionObjective + kernelConstant`, with a constant that
  does not depend on `φ`; the `- log φ` term is the log-Jacobian of the log-normal prior.
* `unnormalizedPosterior_eq_withDensity`: the reweighted prior has Lebesgue density
  likelihood times prior density.
* `isDispersionShrinkageEstimate_iff_posterior_mode`: an estimate is exactly a maximizer of that
  density, i.e. a posterior mode; uniqueness is not claimed in general.
* `exists_isDispersionShrinkageEstimate`: a posterior mode exists for all data with `τ² > 0`.
* `nuHat_eq_zero_imp`, `isDispersionShrinkageEstimate_zero_iff`: plug-in means vanish only on
  all-zero groups, and with all counts zero the estimate is unique and is the prior mode
  `exp (m₀ - τ²)`.
* `hasSum_crudeZ`, `crudeDispersion_moment_equation`: `E zᵢ = μ²_{k(i)} (φ + 1)`, and the moment
  equation returns `φ` exactly at the true means.
* `le_tauSqHat`: `τ̂² ≥ c₀`.
* `waldVarHat_eq_sum_variance`, `waldVarHat_of_unit`: the algebraic identity
  `σ̂²_k = (1 / n_k²) ∑_{k(j) = k} v_j / s_j²`, with `v_j` the negative binomial variance formula
  at mean `μ̂ s_j`, and its reduction to `(μ̂ + φ̃ μ̂²) / n_k` when every `s_j = 1`; no independence
  of counts is formalized.

## Scope

The theorems are about fixed data and fixed hyperparameters; nothing here proves consistency or
optimality of `φ̃`, and the source claims none. The source leaves these choices open, and the file
keeps them as inputs: the median `m̂₀` and the interquartile range of the crude log-dispersions
(no sample-quantile convention is fixed, and `φ̂` can be nonpositive, where its logarithm is
undefined), and the baseline `S̄²`, a Monte Carlo average over simulated pseudo-datasets. The
local false discovery rate of the Wald statistics is
`MathlibExt.Probability.Statistics.TwoGroupsTesting.TwoGroupsModel.localFdr` of a two-groups model;
the source estimates its null density empirically (Efron 2004) and derives no null distribution of
`t_g`, so no calibration of the test is claimed.

## References

* H. Wu, C. Wang and Z. Wu, *A new shrinkage estimator for dispersion improves differential
  expression detection in RNA-seq data*, Biostatistics 14 (2013), no. 2,
  doi:10.1093/biostatistics/kxs033, Sections 3–4.
* B. Efron, *Large-scale simultaneous hypothesis testing: the choice of a null hypothesis*,
  J. Amer. Statist. Assoc. 99 (2004), 96–104.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open scoped NNReal ENNReal

namespace Domains.Biology.Omics.LogNormalDispersionShrinkage

/-! ### The negative binomial law in dispersion form -/

/-- **Dispersion form of the negative binomial mass.** For dispersion `φ > 0` and mean `ν ≥ 0`,
`NB(y; size 1 / φ, mean ν) = Γ(y + 1/φ) / (Γ(1/φ) y!) · (1 / (1 + ν φ))^{1/φ}
· (ν φ / (1 + ν φ))^y`. -/
theorem negBinomialReal_inv_eq_gamma {φ ν : ℝ} (hφ : 0 < φ) (hν : 0 ≤ ν) (y : ℕ) :
    negBinomialReal φ⁻¹ ν y =
      Real.Gamma (y + φ⁻¹) / (Real.Gamma φ⁻¹ * y.factorial) * (1 / (1 + ν * φ)) ^ φ⁻¹ *
        (ν * φ / (1 + ν * φ)) ^ y := by
  have ha : 0 < φ⁻¹ := inv_pos.2 hφ
  have hd : 0 < 1 + ν * φ := by positivity
  have h1 : φ⁻¹ / (φ⁻¹ + ν) = 1 / (1 + ν * φ) := by
    field_simp
  have h2 : ν / (φ⁻¹ + ν) = ν * φ / (1 + ν * φ) := by
    field_simp
  have hG := ProbabilityTheory.Gamma_add_nat_eq ha y
  have hG0 : Real.Gamma φ⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  rw [negBinomialReal, h1, h2, add_comm (y : ℝ), hG]
  field_simp

/-- **Variance in dispersion form.** For `φ > 0` and `ν ≥ 0` the negative binomial law with size
`1 / φ` and mean `ν` has variance `ν + φ ν²`. -/
theorem variance_negBinomialReal_inv {φ ν : ℝ} (hφ : 0 < φ) (hν : 0 ≤ ν) :
    ∑' k : ℕ, (k : ℝ) ^ 2 * negBinomialReal φ⁻¹ ν k -
        (∑' k : ℕ, (k : ℝ) * negBinomialReal φ⁻¹ ν k) ^ 2 = ν + φ * ν ^ 2 := by
  rw [variance_negBinomial (inv_pos.2 hφ) hν, div_inv_eq_mul]
  ring

/-- **Second factorial moment.** For `φ > 0` and `ν ≥ 0`, `E[Y² - Y] = ν² (φ + 1)` under the
negative binomial law with size `1 / φ` and mean `ν`. -/
theorem hasSum_factorialMoment {φ ν : ℝ} (hφ : 0 < φ) (hν : 0 ≤ ν) :
    HasSum (fun k : ℕ => ((k : ℝ) ^ 2 - k) * negBinomialReal φ⁻¹ ν k) (ν ^ 2 * (φ + 1)) := by
  have h := (hasSum_sq_negBinomialReal (inv_pos.2 hφ) hν).sub
    (hasSum_mul_negBinomialReal (inv_pos.2 hφ) hν)
  convert h using 1
  · funext k
    ring
  · rw [div_inv_eq_mul]
    ring

/-! ### The Gamma–Poisson hierarchy with exposure -/

/-- The Gamma law with shape `1 / φ` and rate `1 / (φ μ)` has mean `μ`. -/
theorem gammaMeanDispersion_integral_id {φ μ : ℝ} (hφ : 0 < φ) (hμ : 0 < μ) :
    ∫ x, x ∂gammaMeasure φ⁻¹ (φ * μ)⁻¹ = μ := by
  rw [integral_id_gammaMeasure (inv_pos.2 hφ) (inv_pos.2 (mul_pos hφ hμ))]
  field_simp

/-- **Dispersion is the squared coefficient of variation.** The Gamma law with mean `μ` and
dispersion `φ` (shape `1 / φ`, rate `1 / (φ μ)`) has variance over squared mean equal to `φ`. -/
theorem gammaMeanDispersion_sqCV {φ μ : ℝ} (hφ : 0 < φ) (hμ : 0 < μ) :
    (∫ x, x ^ 2 ∂gammaMeasure φ⁻¹ (φ * μ)⁻¹ - (∫ x, x ∂gammaMeasure φ⁻¹ (φ * μ)⁻¹) ^ 2) /
        (∫ x, x ∂gammaMeasure φ⁻¹ (φ * μ)⁻¹) ^ 2 = φ := by
  rw [integral_sq_gammaMeasure (inv_pos.2 hφ) (inv_pos.2 (mul_pos hφ hμ)),
    gammaMeanDispersion_integral_id hφ hμ]
  field_simp
  ring

/-- **The marginal law is negative binomial with mean `μ s`.** Mixing `Poisson(s θ)` (`s ≥ 0`)
over `θ ~ Gamma(mean μ, dispersion φ)` gives `NB(size 1 / φ, mean μ s)`. -/
theorem marginalLik_meanDispersion {φ μ s : ℝ} (hφ : 0 < φ) (hμ : 0 < μ) (hs : 0 ≤ s) (y : ℕ) :
    MathlibExt.Biology.Omics.HierarchicalCount.marginalLik φ⁻¹ (φ * μ)⁻¹ s y =
      negBinomialReal φ⁻¹ (μ * s) y := by
  rw [MathlibExt.Biology.Omics.HierarchicalCount.marginalLik_eq_negBinomialReal (inv_pos.2 hφ)
    (inv_pos.2 (mul_pos hφ hμ)) hs]
  congr 1
  field_simp

/-! ### The conditional posterior of the dispersion -/

variable {n : ℕ}

/-- The negative binomial likelihood `∏ᵢ NB(yᵢ; size 1 / φ, mean νᵢ)` of one gene's counts. -/
def nbLikelihood (y : Fin n → ℕ) (ν : Fin n → ℝ) (φ : ℝ) : ℝ :=
  ∏ i, negBinomialReal φ⁻¹ (ν i) (y i)

/-- The logarithm of likelihood times log-normal prior density at `φ`. -/
def logPosteriorKernel (m₀ : ℝ) (τ2 : ℝ≥0) (y : Fin n → ℕ) (ν : Fin n → ℝ) (φ : ℝ) : ℝ :=
  log (nbLikelihood y ν φ * logNormalPDFReal m₀ τ2 φ)

/-- The right side of Eq. (4.1) of Wu, Wang and Wu (2013) without its constant:
`∑ᵢ [log Γ(yᵢ + 1/φ) - log Γ(1/φ) - (yᵢ + 1/φ) log(1 + νᵢ φ) + yᵢ log φ]
- (log φ - m₀)² / (2 τ²) - log φ`. -/
def dispersionObjective (m₀ : ℝ) (τ2 : ℝ≥0) (y : Fin n → ℕ) (ν : Fin n → ℝ) (φ : ℝ) : ℝ :=
  ∑ i, (log (Real.Gamma (y i + φ⁻¹)) - log (Real.Gamma φ⁻¹) -
      (y i + φ⁻¹) * log (1 + ν i * φ) + y i * log φ) -
    (log φ - m₀) ^ 2 / (2 * τ2) - log φ

/-- The part of the log posterior kernel that does not depend on `φ`:
`∑ᵢ (yᵢ log νᵢ - log yᵢ!) - log √(2 π τ²)`. -/
def kernelConstant (τ2 : ℝ≥0) (y : Fin n → ℕ) (ν : Fin n → ℝ) : ℝ :=
  ∑ i, (y i * log (ν i) - log ((y i).factorial : ℝ)) - log √(2 * π * τ2)

/-- The likelihood term of one observation is positive when `ν > 0`, or when `ν = 0` and the
count is `0`. -/
theorem negBinomialReal_inv_pos {φ ν : ℝ} (hφ : 0 < φ) (hν : 0 ≤ ν) {y : ℕ}
    (hy : ν = 0 → y = 0) : 0 < negBinomialReal φ⁻¹ ν y := by
  rcases hν.eq_or_lt with h | h
  · rw [← h, hy h.symm, negBinomialReal_mean_zero (inv_pos.2 hφ)]
    simp
  · exact negBinomialReal_pos (inv_pos.2 hφ) h y

/-- **Log-likelihood of one observation in dispersion form.** For `φ > 0`, `ν ≥ 0` and `y = 0`
whenever `ν = 0`, `log NB(y; 1/φ, ν) = log Γ(y + 1/φ) - log Γ(1/φ) - log y!
- (y + 1/φ) log(1 + ν φ) + y log φ + y log ν`. -/
theorem log_negBinomialReal_inv {φ ν : ℝ} (hφ : 0 < φ) (hν : 0 ≤ ν) {y : ℕ}
    (hy : ν = 0 → y = 0) :
    log (negBinomialReal φ⁻¹ ν y) =
      log (Real.Gamma (y + φ⁻¹)) - log (Real.Gamma φ⁻¹) - log (y.factorial : ℝ) -
        (y + φ⁻¹) * log (1 + ν * φ) + y * log φ + y * log ν := by
  have ha : 0 < φ⁻¹ := inv_pos.2 hφ
  rcases hν.eq_or_lt with h | h
  · rw [← h, hy h.symm, negBinomialReal_mean_zero ha]
    simp
  · have hd : 0 < 1 + ν * φ := by positivity
    have hG1 : 0 < Real.Gamma (y + φ⁻¹) := Real.Gamma_pos_of_pos (by positivity)
    have hG2 : 0 < Real.Gamma φ⁻¹ := Real.Gamma_pos_of_pos ha
    have hf : (0 : ℝ) < y.factorial := by exact_mod_cast Nat.factorial_pos y
    rw [negBinomialReal_inv_eq_gamma hφ hν, log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_div hG1.ne' (by positivity),
      log_mul hG2.ne' hf.ne', log_rpow (by positivity), log_pow, one_div, log_inv,
      log_div (by positivity) hd.ne', log_mul h.ne' hφ.ne']
    ring

/-- The likelihood is positive under the same conditions. -/
theorem nbLikelihood_pos {y : Fin n → ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (hy : ∀ i, ν i = 0 → y i = 0) {φ : ℝ} (hφ : 0 < φ) : 0 < nbLikelihood y ν φ :=
  prod_pos fun i _ => negBinomialReal_inv_pos hφ (hν i) (hy i)

/-- The likelihood is at most `1`, each factor being a probability. -/
theorem nbLikelihood_le_one {y : Fin n → ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 ≤ ν i) {φ : ℝ}
    (hφ : 0 < φ) : nbLikelihood y ν φ ≤ 1 := by
  refine prod_le_one₀ (fun i _ => negBinomialReal_nonneg (inv_pos.2 hφ) (hν i) _) fun i _ => ?_
  exact le_hasSum (hasSum_negBinomialReal (inv_pos.2 hφ) (hν i)) (y i)
    fun j _ => negBinomialReal_nonneg (inv_pos.2 hφ) (hν i) j

/-- **Eq. (4.1) of Wu, Wang and Wu (2013).** For `τ² ≠ 0`, nonnegative means `νᵢ` (with
`yᵢ = 0` whenever `νᵢ = 0`) and `φ > 0`, the logarithm of likelihood times log-normal prior
density is `dispersionObjective` plus `kernelConstant`, which does not depend on `φ`. -/
theorem logPosteriorKernel_eq {m₀ : ℝ} {τ2 : ℝ≥0} (hτ : τ2 ≠ 0) {y : Fin n → ℕ}
    {ν : Fin n → ℝ} (hν : ∀ i, 0 ≤ ν i) (hy : ∀ i, ν i = 0 → y i = 0) {φ : ℝ} (hφ : 0 < φ) :
    logPosteriorKernel m₀ τ2 y ν φ =
      dispersionObjective m₀ τ2 y ν φ + kernelConstant τ2 y ν := by
  rw [logPosteriorKernel, log_mul (nbLikelihood_pos hν hy hφ).ne'
    (logNormalPDFReal_pos m₀ hτ hφ).ne', log_logNormalPDFReal m₀ hτ hφ, nbLikelihood,
    log_prod (fun i _ => (negBinomialReal_inv_pos hφ (hν i) (hy i)).ne')]
  simp only [log_negBinomialReal_inv hφ (hν _) (hy _), dispersionObjective, kernelConstant]
  have hsplit : ∀ i, log (Real.Gamma (y i + φ⁻¹)) - log (Real.Gamma φ⁻¹) -
      log ((y i).factorial : ℝ) - (y i + φ⁻¹) * log (1 + ν i * φ) + y i * log φ + y i * log (ν i) =
      (log (Real.Gamma (y i + φ⁻¹)) - log (Real.Gamma φ⁻¹) -
        (y i + φ⁻¹) * log (1 + ν i * φ) + y i * log φ) +
      (y i * log (ν i) - log ((y i).factorial : ℝ)) := fun i => by ring
  simp only [hsplit, sum_add_distrib]
  ring

/-- The likelihood is measurable in the dispersion. -/
theorem measurable_nbLikelihood (y : Fin n → ℕ) (ν : Fin n → ℝ) :
    Measurable (nbLikelihood y ν) := by
  unfold nbLikelihood negBinomialReal
  refine Finset.measurable_prod _ fun i _ => ?_
  have hp : Measurable fun φ : ℝ => (ascPochhammer ℝ (y i)).eval φ⁻¹ :=
    (Polynomial.continuous _).measurable.comp measurable_inv
  fun_prop

/-- The log-normal prior reweighted by the likelihood, an unnormalized form of the conditional
posterior of `φ`; its total mass is the marginal likelihood. -/
def unnormalizedPosterior (m₀ : ℝ) (τ2 : ℝ≥0) (y : Fin n → ℕ) (ν : Fin n → ℝ) : Measure ℝ :=
  (logNormalMeasure m₀ τ2).withDensity fun φ => ENNReal.ofReal (nbLikelihood y ν φ)

/-- **Lebesgue density of the posterior.** For `τ² ≠ 0` the reweighted prior has density
likelihood times log-normal prior density with respect to Lebesgue measure. -/
theorem unnormalizedPosterior_eq_withDensity (m₀ : ℝ) {τ2 : ℝ≥0} (hτ : τ2 ≠ 0)
    (y : Fin n → ℕ) (ν : Fin n → ℝ) :
    unnormalizedPosterior m₀ τ2 y ν =
      volume.withDensity fun φ =>
        ENNReal.ofReal (nbLikelihood y ν φ * logNormalPDFReal m₀ τ2 φ) := by
  rw [unnormalizedPosterior, logNormalMeasure_eq_withDensity m₀ hτ,
    ← withDensity_mul _ (measurable_logNormalPDF m₀ τ2)
      (measurable_nbLikelihood y ν).ennreal_ofReal]
  congr 1
  funext φ
  rw [Pi.mul_apply, logNormalPDF, ← ENNReal.ofReal_mul (logNormalPDFReal_nonneg m₀ τ2 φ),
    mul_comm]

/-! ### Plug-in means -/

section PlugIn

variable {K : Type*} [DecidableEq K]

/-- The number `n_c` of samples in group `c`. -/
def groupSize (k : Fin n → K) (c : K) : ℕ := #{j | k j = c}

/-- The plug-in group mean `μ̂_c = (1 / n_c) ∑_{k(j) = c} y_j / s_j`. -/
def groupMeanHat (y : Fin n → ℕ) (s : Fin n → ℝ) (k : Fin n → K) (c : K) : ℝ :=
  (∑ j with k j = c, (y j : ℝ) / s j) / groupSize k c

/-- The plug-in mean `ν̂ᵢ = sᵢ μ̂_{k(i)}` of count `i`. -/
def nuHat (y : Fin n → ℕ) (s : Fin n → ℝ) (k : Fin n → K) (i : Fin n) : ℝ :=
  groupMeanHat y s k (k i) * s i

theorem groupSize_pos (k : Fin n → K) (i : Fin n) : 0 < groupSize k (k i) :=
  card_pos.2 ⟨i, by simp⟩

theorem groupMeanHat_nonneg (y : Fin n → ℕ) {s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (k : Fin n → K) (c : K) : 0 ≤ groupMeanHat y s k c :=
  div_nonneg (sum_nonneg fun j _ => div_nonneg (Nat.cast_nonneg _) (hs j).le) (Nat.cast_nonneg _)

theorem nuHat_nonneg (y : Fin n → ℕ) {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) (k : Fin n → K)
    (i : Fin n) : 0 ≤ nuHat y s k i :=
  mul_nonneg (groupMeanHat_nonneg y hs k _) (hs i).le

/-- **A plug-in mean vanishes only on an all-zero group.** With positive normalizing factors,
`ν̂ᵢ = 0` forces `yᵢ = 0`, so the plug-in means satisfy the hypothesis of
`logPosteriorKernel_eq`. -/
theorem nuHat_eq_zero_imp (y : Fin n → ℕ) {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) (k : Fin n → K)
    (i : Fin n) (h : nuHat y s k i = 0) : y i = 0 := by
  have hg : groupMeanHat y s k (k i) = 0 :=
    (mul_eq_zero.1 h).resolve_right (hs i).ne'
  have hn : (groupSize k (k i) : ℝ) ≠ 0 := by exact_mod_cast (groupSize_pos k i).ne'
  have hsum : ∑ j with k j = k i, (y j : ℝ) / s j = 0 :=
    (div_eq_zero_iff.1 hg).resolve_right hn
  have hall := (sum_eq_zero_iff_of_nonneg fun j _ => div_nonneg (Nat.cast_nonneg (y j))
    (hs j).le).1 hsum i (by simp)
  have : (y i : ℝ) = 0 := (div_eq_zero_iff.1 hall).resolve_right (hs i).ne'
  exact_mod_cast this

/-- With all counts zero every plug-in mean is zero. -/
theorem nuHat_of_zero {y : Fin n → ℕ} (hy : ∀ i, y i = 0) (s : Fin n → ℝ) (k : Fin n → K)
    (i : Fin n) : nuHat y s k i = 0 := by
  simp [nuHat, groupMeanHat, hy]

end PlugIn

/-! ### The shrinkage estimate -/

/-- **A shrinkage estimate.** `φ` is an estimate when `φ > 0` maximizes
`dispersionObjective m₀ τ² y ν` over the positive dispersions. Applied to the plug-in means
`nuHat` and estimated hyperparameters such a `φ` is an estimate `φ̃_g` in the sense of Wu, Wang and
Wu (2013): one exists (`exists_isDispersionShrinkageEstimate`), and it is unique where that is
proved separately, as in the all-zero case `isDispersionShrinkageEstimate_zero_iff`. -/
def IsDispersionShrinkageEstimate (m₀ : ℝ) (τ2 : ℝ≥0) (y : Fin n → ℕ) (ν : Fin n → ℝ)
    (φ : ℝ) : Prop :=
  0 < φ ∧ ∀ ψ, 0 < ψ → dispersionObjective m₀ τ2 y ν ψ ≤ dispersionObjective m₀ τ2 y ν φ

/-- **An estimate is a posterior mode.** Under the hypotheses of `logPosteriorKernel_eq`, `φ` is
an estimate exactly when `φ > 0` maximizes likelihood times prior density over all real `ψ`,
the Lebesgue density of `unnormalizedPosterior`. -/
theorem isDispersionShrinkageEstimate_iff_posterior_mode {m₀ : ℝ} {τ2 : ℝ≥0} (hτ : τ2 ≠ 0)
    {y : Fin n → ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 ≤ ν i) (hy : ∀ i, ν i = 0 → y i = 0)
    {φ : ℝ} :
    IsDispersionShrinkageEstimate m₀ τ2 y ν φ ↔
      0 < φ ∧ ∀ ψ, nbLikelihood y ν ψ * logNormalPDFReal m₀ τ2 ψ ≤
        nbLikelihood y ν φ * logNormalPDFReal m₀ τ2 φ := by
  have hpos : ∀ ψ, 0 < ψ → 0 < nbLikelihood y ν ψ * logNormalPDFReal m₀ τ2 ψ :=
    fun ψ hψ => mul_pos (nbLikelihood_pos hν hy hψ) (logNormalPDFReal_pos m₀ hτ hψ)
  have hlog : ∀ ψ, 0 < ψ → ∀ φ, 0 < φ →
      (nbLikelihood y ν ψ * logNormalPDFReal m₀ τ2 ψ ≤
        nbLikelihood y ν φ * logNormalPDFReal m₀ τ2 φ ↔
        dispersionObjective m₀ τ2 y ν ψ ≤ dispersionObjective m₀ τ2 y ν φ) := by
    intro ψ hψ φ hφ
    rw [← log_le_log_iff (hpos ψ hψ) (hpos φ hφ)]
    change logPosteriorKernel m₀ τ2 y ν ψ ≤ logPosteriorKernel m₀ τ2 y ν φ ↔ _
    rw [logPosteriorKernel_eq hτ hν hy hψ, logPosteriorKernel_eq hτ hν hy hφ, add_le_add_iff_right]
  constructor
  · rintro ⟨hφ, h⟩
    refine ⟨hφ, fun ψ => ?_⟩
    rcases le_or_gt ψ 0 with hψ | hψ
    · rw [logNormalPDFReal_of_nonpos m₀ τ2 hψ, mul_zero]
      exact (hpos φ hφ).le
    · exact (hlog ψ hψ φ hφ).2 (h ψ hψ)
  · rintro ⟨hφ, h⟩
    exact ⟨hφ, fun ψ hψ => (hlog ψ hψ φ hφ).1 (h ψ)⟩

/-- Continuity of `u ↦ log Γ(c + e^{-u})` for `c ≥ 0`. -/
private lemma continuous_log_gamma_add_exp_neg {c : ℝ} (hc : 0 ≤ c) :
    Continuous fun u : ℝ => log (Real.Gamma (c + exp (-u))) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  have hx : 0 < c + exp (-u) := by positivity
  have hG : ContinuousAt Real.Gamma (c + exp (-u)) :=
    (Real.differentiableAt_Gamma fun m => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith).continuousAt
  have hin : ContinuousAt (fun u : ℝ => c + exp (-u)) u := by fun_prop
  exact (ContinuousAt.comp (g := Real.Gamma) (f := fun u : ℝ => c + exp (-u)) hG hin).log
    (Real.Gamma_pos_of_pos hx).ne'

/-- `dispersionObjective` in the coordinate `u = log φ`. -/
private lemma dispersionObjective_exp (m₀ : ℝ) (τ2 : ℝ≥0) (y : Fin n → ℕ) (ν : Fin n → ℝ)
    (u : ℝ) :
    dispersionObjective m₀ τ2 y ν (exp u) =
      ∑ i, (log (Real.Gamma (y i + exp (-u))) - log (Real.Gamma (exp (-u))) -
        (y i + exp (-u)) * log (1 + ν i * exp u) + y i * u) -
      (u - m₀) ^ 2 / (2 * τ2) - u := by
  simp only [dispersionObjective, log_exp, exp_neg]

/-- **A posterior mode exists.** For `τ² ≠ 0`, nonnegative means `νᵢ` with `yᵢ = 0` whenever
`νᵢ = 0`, `dispersionObjective` attains its maximum over the positive dispersions. Each likelihood
factor is at most `1`, so the log-normal penalty, which tends to `-∞` at both ends of `(0, ∞)`,
makes the objective coercive in `log φ`. -/
theorem exists_isDispersionShrinkageEstimate (m₀ : ℝ) {τ2 : ℝ≥0} (hτ : τ2 ≠ 0)
    {y : Fin n → ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 ≤ ν i) (hy : ∀ i, ν i = 0 → y i = 0) :
    ∃ φ, IsDispersionShrinkageEstimate m₀ τ2 y ν φ := by
  have hτ' : (0 : ℝ) < τ2 := lt_of_le_of_ne τ2.2 (Ne.symm (by exact_mod_cast hτ))
  set g : ℝ → ℝ := fun u => dispersionObjective m₀ τ2 y ν (exp u) with hg
  have hcont : Continuous g := by
    have : g = fun u => ∑ i, (log (Real.Gamma (y i + exp (-u))) - log (Real.Gamma (exp (-u))) -
        (y i + exp (-u)) * log (1 + ν i * exp u) + y i * u) -
        (u - m₀) ^ 2 / (2 * τ2) - u := funext (dispersionObjective_exp m₀ τ2 y ν)
    rw [this]
    refine Continuous.sub (Continuous.sub (continuous_finsetSum _ fun i _ => ?_) (by fun_prop))
      continuous_id
    have h1 := continuous_log_gamma_add_exp_neg (Nat.cast_nonneg (α := ℝ) (y i))
    have h2 : Continuous fun u : ℝ => log (Real.Gamma (exp (-u))) := by
      simpa using continuous_log_gamma_add_exp_neg (le_refl (0 : ℝ))
    have h3 : Continuous fun u : ℝ => log (1 + ν i * exp u) :=
      Continuous.log (by fun_prop) fun u => (by have := hν i; positivity : 0 < 1 + ν i * exp u).ne'
    fun_prop
  -- an upper bound by the log prior density
  set C := kernelConstant τ2 y ν + log √(2 * π * τ2) with hC
  have hbound : ∀ u, g u ≤ -(u - (m₀ - τ2)) ^ 2 / (2 * τ2) + (τ2 / 2 - m₀ - C) := by
    intro u
    have hk := logPosteriorKernel_eq (m₀ := m₀) hτ hν hy (exp_pos u)
    rw [logPosteriorKernel, log_mul (nbLikelihood_pos hν hy (exp_pos u)).ne'
      (logNormalPDFReal_pos m₀ hτ (exp_pos u)).ne', log_logNormalPDFReal m₀ hτ (exp_pos u),
      log_exp] at hk
    have hl : log (nbLikelihood y ν (exp u)) ≤ 0 :=
      log_nonpos (nbLikelihood_pos hν hy (exp_pos u)).le (nbLikelihood_le_one hν (exp_pos u))
    have hsq : -(u - m₀) ^ 2 / (2 * τ2) - u =
        -(u - (m₀ - τ2)) ^ 2 / (2 * τ2) + τ2 / 2 - m₀ := by
      field_simp
      ring
    simp only [hg]
    linarith
  set a := m₀ - (τ2 : ℝ)
  set K := (τ2 : ℝ) / 2 - m₀ - C
  set R := 2 * τ2 * |K - g 0| + 1 with hR
  have hR1 : 1 ≤ R := by have := abs_nonneg (K - g 0); rw [hR]; nlinarith
  have hev : ∀ᶠ u in cocompact ℝ, R + |a| ≤ ‖u‖ :=
    tendsto_norm_cocompact_atTop.eventually_ge_atTop _
  obtain ⟨u₀, hu₀⟩ := hcont.exists_forall_ge' 0 (hev.mono fun u hu => by
    have habs : R ≤ |u - a| := by
      have := abs_sub_abs_le_abs_sub u a
      rw [Real.norm_eq_abs] at hu
      linarith
    have hsq : R ^ 2 ≤ (u - a) ^ 2 := by
      rw [← sq_abs (u - a)]
      exact pow_le_pow_left₀ (by linarith) habs 2
    have hRK : 2 * τ2 * (K - g 0) ≤ R ^ 2 := by
      have := le_abs_self (K - g 0)
      nlinarith
    have hdiv : K - g 0 ≤ (u - a) ^ 2 / (2 * τ2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have := hbound u
    have hneg : -(u - a) ^ 2 / (2 * τ2) = -((u - a) ^ 2 / (2 * τ2)) := neg_div _ _
    linarith)
  refine ⟨exp u₀, exp_pos u₀, fun ψ hψ => ?_⟩
  have := hu₀ (log ψ)
  simp only [hg, exp_log hψ] at this
  exact this

/-- **All counts zero: the estimate is the prior mode.** When every count and every mean is
zero the likelihood is constant and the estimate is `exp (m₀ - τ²)`, the mode of the log-normal
prior on the scale of `φ`, not its median `exp m₀`. -/
theorem isDispersionShrinkageEstimate_zero_iff {m₀ : ℝ} {τ2 : ℝ≥0} (hτ : τ2 ≠ 0)
    {y : Fin n → ℕ} {ν : Fin n → ℝ} (hy0 : ∀ i, y i = 0) (hν0 : ∀ i, ν i = 0) {φ : ℝ} :
    IsDispersionShrinkageEstimate m₀ τ2 y ν φ ↔ φ = exp (m₀ - τ2) := by
  have hobj : ∀ ψ, 0 < ψ →
      dispersionObjective m₀ τ2 y ν ψ = log (logNormalPDFReal m₀ τ2 ψ) + log √(2 * π * τ2) := by
    intro ψ hψ
    rw [log_logNormalPDFReal m₀ hτ hψ, dispersionObjective]
    simp [hy0, hν0, neg_div]
  have hiff : ∀ ψ, 0 < ψ → ∀ φ, 0 < φ →
      (dispersionObjective m₀ τ2 y ν ψ ≤ dispersionObjective m₀ τ2 y ν φ ↔
        logNormalPDFReal m₀ τ2 ψ ≤ logNormalPDFReal m₀ τ2 φ) := by
    intro ψ hψ φ hφ
    rw [hobj ψ hψ, hobj φ hφ, add_le_add_iff_right,
      log_le_log_iff (logNormalPDFReal_pos m₀ hτ hψ) (logNormalPDFReal_pos m₀ hτ hφ)]
  constructor
  · rintro ⟨hφ, h⟩
    have hle := (hiff _ (exp_pos (m₀ - τ2)) φ hφ).1 (h _ (exp_pos (m₀ - τ2)))
    exact (logNormalPDFReal_eq_mode_iff m₀ hτ hφ).1
      (le_antisymm (logNormalPDFReal_le_mode m₀ hτ φ) hle)
  · rintro rfl
    exact ⟨exp_pos _, fun ψ hψ => (hiff ψ hψ _ (exp_pos _)).2 (logNormalPDFReal_le_mode m₀ hτ ψ)⟩

/-! ### Hyperparameters -/

section Hyper

variable {K : Type*} [DecidableEq K]

/-- The method-of-moments variable `zᵢ = (yᵢ² - yᵢ) / sᵢ²`. -/
def crudeZ (y : Fin n → ℕ) (s : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((y i : ℝ) ^ 2 - y i) / s i ^ 2

/-- The crude dispersion estimate `φ̂ = ∑ᵢ zᵢ / ∑ᵢ μ̂²_{k(i)} - 1`; it can be `≤ 0`. -/
def crudeDispersion (y : Fin n → ℕ) (s : Fin n → ℝ) (k : Fin n → K) : ℝ :=
  (∑ i, crudeZ y s i) / (∑ i, groupMeanHat y s k (k i) ^ 2) - 1

/-- **First moment of `z`.** If `Y ~ NB(size 1 / φ, mean μ s)` with `s > 0`, then
`E[(Y² - Y) / s²] = μ² (φ + 1)`, the same for every sample of a group. -/
theorem hasSum_crudeZ {φ μ s : ℝ} (hφ : 0 < φ) (hμ : 0 ≤ μ) (hs : 0 < s) :
    HasSum (fun k : ℕ => ((k : ℝ) ^ 2 - k) / s ^ 2 * negBinomialReal φ⁻¹ (μ * s) k)
      (μ ^ 2 * (φ + 1)) := by
  have h := (hasSum_factorialMoment hφ (mul_nonneg hμ hs.le)).div_const (s ^ 2)
  convert h using 1
  · funext k
    ring
  · field_simp

/-- **The moment equation is exact at the true means.** If every `zᵢ` is replaced by its mean
`μ²_{k(i)} (φ + 1)` and the plug-in means by the true means, the crude estimate returns `φ`. -/
theorem crudeDispersion_moment_equation (μ : Fin n → ℝ) (hμ : ∑ i, μ i ^ 2 ≠ 0) (φ : ℝ) :
    (∑ i, μ i ^ 2 * (φ + 1)) / (∑ i, μ i ^ 2) - 1 = φ := by
  rw [← sum_mul, mul_div_cancel_left₀ _ hμ]
  ring

/-- The estimate `τ̂² = max ((iqr / 1.349)² - S̄², c₀)` from the interquartile range of the crude
log-dispersions, the simulated baseline `S̄²` and the floor `c₀` (`0.01` in the source). -/
def tauSqHat (iqr Sbar2 c₀ : ℝ) : ℝ := max ((iqr / 1.349) ^ 2 - Sbar2) c₀

theorem le_tauSqHat (iqr Sbar2 c₀ : ℝ) : c₀ ≤ tauSqHat iqr Sbar2 c₀ := le_max_right _ _

/-- With a positive floor `τ̂² > 0`, so the log-normal prior it defines is a proper density. -/
theorem tauSqHat_pos (iqr Sbar2 : ℝ) {c₀ : ℝ} (hc : 0 < c₀) : 0 < tauSqHat iqr Sbar2 c₀ :=
  hc.trans_le (le_tauSqHat _ _ _)

end Hyper

/-! ### The Wald statistic -/

section Wald

variable {K : Type*} [DecidableEq K]

/-- The plug-in variance of the group mean `μ̂_c`:
`σ̂²_c = (1 / n_c²) (μ̂_c ∑_{k(j) = c} 1 / s_j + n_c μ̂_c² φ̃)`. -/
def waldVarHat (s : Fin n → ℝ) (k : Fin n → K) (c : K) (μ φ : ℝ) : ℝ :=
  (μ * ∑ j with k j = c, (s j)⁻¹ + groupSize k c * μ ^ 2 * φ) / (groupSize k c : ℝ) ^ 2

/-- The two-group Wald statistic `t = (μ̂₁ - μ̂₂) / √(σ̂₁² + σ̂₂²)`. -/
def waldStat (μ₁ μ₂ v₁ v₂ : ℝ) : ℝ := (μ₁ - μ₂) / √(v₁ + v₂)

/-- **The plug-in Wald variance as a sum of negative binomial variance formulas.** An algebraic
identity: `σ̂²_c = (1 / n_c²) ∑_{k(j) = c} v_j / s_j²`, where `v_j`, the second moment minus the
squared mean of the negative binomial law with size `1 / φ` and mean `μ s_j`, equals
`μ s_j + φ (μ s_j)²` (`variance_negBinomialReal_inv`). No independence of counts and no
data-generating law are assumed or formalized. -/
theorem waldVarHat_eq_sum_variance (k : Fin n → K) (c : K) {s : Fin n → ℝ}
    (hs : ∀ j, 0 < s j) {μ φ : ℝ} (hμ : 0 ≤ μ) (hφ : 0 < φ) :
    waldVarHat s k c μ φ =
      (∑ j with k j = c, (∑' m : ℕ, (m : ℝ) ^ 2 * negBinomialReal φ⁻¹ (μ * s j) m -
        (∑' m : ℕ, (m : ℝ) * negBinomialReal φ⁻¹ (μ * s j) m) ^ 2) / s j ^ 2) /
        (groupSize k c : ℝ) ^ 2 := by
  simp only [variance_negBinomialReal_inv hφ (mul_nonneg hμ (hs _).le)]
  rw [waldVarHat, groupSize, mul_sum]
  congr 1
  have : ∀ j ∈ ({j | k j = c} : Finset (Fin n)),
      (μ * s j + φ * (μ * s j) ^ 2) / s j ^ 2 = μ * (s j)⁻¹ + μ ^ 2 * φ := by
    intro j _
    have := (hs j).ne'
    field_simp
  rw [sum_congr rfl this, sum_add_distrib, sum_const, nsmul_eq_mul]
  ring

/-- **Without normalization.** If every `s_j = 1` and group `c` is nonempty,
`σ̂²_c = (μ̂_c + φ̃ μ̂_c²) / n_c`. -/
theorem waldVarHat_of_unit (k : Fin n → K) (c : K) {s : Fin n → ℝ} (hs : ∀ j, s j = 1)
    (hc : groupSize k c ≠ 0) (μ φ : ℝ) :
    waldVarHat s k c μ φ = (μ + φ * μ ^ 2) / groupSize k c := by
  have hn : (groupSize k c : ℝ) ≠ 0 := by exact_mod_cast hc
  simp only [waldVarHat, hs, inv_one, sum_const, nsmul_eq_mul, mul_one]
  rw [← groupSize]
  field_simp

/-- Exchanging the two groups changes the sign of the Wald statistic. -/
theorem waldStat_swap (μ₁ μ₂ v₁ v₂ : ℝ) : waldStat μ₂ μ₁ v₂ v₁ = -waldStat μ₁ μ₂ v₁ v₂ := by
  rw [waldStat, waldStat, add_comm v₂, ← neg_div, neg_sub]

end Wald

end Domains.Biology.Omics.LogNormalDispersionShrinkage
