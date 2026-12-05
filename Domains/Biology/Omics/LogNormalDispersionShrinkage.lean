/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.HierarchicalCount
public import MathlibExt.Probability.Distributions.GammaMomentMatching
public import MathlibExt.Probability.Distributions.LogNormal

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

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
mean `ν`, whose dispersion-form mass, log-mass and moments live in
`MathlibExt.Probability.Distributions.NegativeBinomial`; the Gamma law with mean `μ` and dispersion
`φ` is `ProbabilityTheory.gammaMeasureOfMoments μ (φ μ²)`; the log-normal prior density is
`ProbabilityTheory.logNormalPDFReal m₀ τ²`, the density of
`ProbabilityTheory.logNormalMeasure m₀ τ²` on the original scale of `φ`, including the Jacobian
factor `1 / φ`.

Lean's conventions `Real.log 0 = 0`, `Real.log x = Real.log |x|` and `x / 0 = 0` give the
definitions below finite values at points the source leaves undefined; each docstring states
them. The likelihood and the reweighted prior are functions of given counts and means, not a joint
law of dispersions, rates and counts.

## Main definitions

* `nbLikelihood y ν φ = ∏ᵢ negBinomialReal φ⁻¹ νᵢ yᵢ`.
* `logPosteriorKernel m₀ τ² y ν φ = Real.log (nbLikelihood y ν φ * logNormalPDFReal m₀ τ² φ)`.
* `dispersionObjective m₀ τ² y ν φ`: the right side of Eq. (4.1) without its constant,
  `∑ᵢ [log Γ(yᵢ + 1/φ) - log Γ(1/φ) - (yᵢ + 1/φ) log(1 + νᵢ φ) + yᵢ log φ]
  - (log φ - m₀)² / (2 τ²) - log φ`.
* `unnormalizedPosterior m₀ τ² y ν`: `(logNormalMeasure m₀ τ²).withDensity` of
  `ENNReal.ofReal ∘ nbLikelihood y ν`.
* `groupMeanHat`, `nuHat`: the plug-in means `μ̂_{g,k} = (1 / n_k) ∑_{k(i) = k} yᵢ / sᵢ` and
  `ν̂ᵢ = sᵢ μ̂_{g,k(i)}`.
* `IsDispersionShrinkageEstimate m₀ τ² y ν φ`: `φ > 0` maximizes `dispersionObjective`.
* `countZ s m = (m² - m) / s²`, `crudeZ y s i = countZ sᵢ yᵢ`, and
  `crudeDispersion y s k = ∑ᵢ zᵢ / ∑ᵢ μ̂²_{k(i)} - 1`.
* `tauSqHat iqr S̄² c₀ = max ((iqr / 1.349)² - S̄², c₀)`.
* `waldVarHat`, `waldStat`: the plug-in variance of a group mean and the two-group Wald statistic.

## Main results

* `integral_poissonExposureLik_gammaMeasureOfMoments`: for `φ, μ > 0` and `s ≥ 0`, mixing
  `Poisson(s θ)` over the Gamma law with mean `μ` and variance `φ μ²` gives `NB(1 / φ, μ s)`.
* `logPosteriorKernel_eq`: **Eq. (4.1).** For `τ² ≠ 0`, `νᵢ ≥ 0` with `yᵢ = 0` whenever `νᵢ = 0`,
  and `φ > 0`, `log (likelihood · prior density) = dispersionObjective + kernelConstant`, with a
  constant that does not depend on `φ`; the `- log φ` term is the log-Jacobian of the log-normal
  prior.
* `unnormalizedPosterior_eq_withDensity`: for `τ² ≠ 0` the reweighted prior has Lebesgue density
  likelihood times prior density.
* `isDispersionShrinkageEstimate_iff_posterior_mode`: for `τ² ≠ 0`, `νᵢ ≥ 0` and `yᵢ = 0`
  whenever `νᵢ = 0`, an estimate is exactly a maximizer of that density, i.e. a posterior mode.
* `exists_isDispersionShrinkageEstimate`: for `τ² ≠ 0`, `νᵢ ≥ 0` and `yᵢ = 0` whenever `νᵢ = 0`,
  an estimate exists.
* `nuHat_eq_zero_imp`, `isDispersionShrinkageEstimate_zero_iff`: with positive normalizing factors
  a zero plug-in mean forces a zero count, and for `τ² ≠ 0` with all counts and means zero the
  estimate is unique and is the prior mode `exp (m₀ - τ²)`.
* `hasSum_countZ`, `crudeDispersion_population_moment`: `E[countZ s Y] = μ² (φ + 1)` for
  `Y ~ NB(1 / φ, μ s)` with `φ > 0`, `μ ≥ 0` and `s > 0`; and if each `Yᵢ ~ NB(1 / φ, μ_{k(i)} sᵢ)`
  with `φ > 0`, `μ_c ≥ 0`, `sᵢ > 0` and `∑ᵢ μ²_{k(i)} ≠ 0`, the ratio defining `crudeDispersion`,
  with each `zᵢ` replaced by its expectation and each plug-in mean by the true mean, is `φ`.
* `le_tauSqHat`, `tauSqHat_toNNReal`: `τ̂² ≥ c₀`, and for `c₀ > 0` it is a nonzero prior variance
  in `ℝ≥0`.
* `waldVarHat_eq_sum_variance`, `waldVarHat_of_unit`: for `s_j > 0`, `μ̂ ≥ 0` and `φ̃ > 0`, the
  algebraic identity `σ̂²_k = (1 / n_k²) ∑_{k(j) = k} v_j / s_j²`, with `v_j` the negative binomial
  second moment minus squared mean at mean `μ̂ s_j`, and its reduction to `(μ̂ + φ̃ μ̂²) / n_k` when
  every `s_j = 1`; the identity involves no law of the counts.

## Scope

The theorems are about fixed data and fixed hyperparameters, and concern neither consistency
nor optimality of `φ̃`, which the source does not claim. The source leaves these choices open,
and they stay inputs: the median `m̂₀` and the interquartile range of the crude log-dispersions
(no sample-quantile convention is fixed, and `φ̂` can be nonpositive, where its logarithm is
undefined), and the baseline `S̄²`, a Monte Carlo average over simulated pseudo-datasets. The source
assesses the Wald statistics with a local false discovery rate against an empirical null
(Efron 2004), such as `MathlibExt.Probability.Statistics.TwoGroupsTesting.TwoGroupsModel.localFdr`
of a two-groups model; the source does not derive the null distribution of `t_g`, and nothing here
calibrates the test.

## References

* H. Wu, C. Wang and Z. Wu, *A new shrinkage estimator for dispersion improves differential
  expression detection in RNA-seq data*, Biostatistics 14 (2013), no. 2,
  doi:10.1093/biostatistics/kxs033, Sections 3–4.
* B. Efron, *Large-scale simultaneous hypothesis testing*, J. Amer. Statist. Assoc. 99 (2004),
  96–104.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open scoped NNReal ENNReal

namespace Domains.Biology.Omics.LogNormalDispersionShrinkage

/-! ### The Gamma–Poisson hierarchy with exposure -/

/-- **The marginal law is negative binomial with mean `μ s`.** For `φ > 0`, `μ > 0` and `s ≥ 0`,
mixing `Poisson(s θ)` over `θ ~ gammaMeasureOfMoments μ (φ μ²)`, the Gamma law with mean `μ` and
variance `φ μ²` (`integral_id_gammaMeasureOfMoments`, `variance_id_gammaMeasureOfMoments`; shape
`1 / φ`, rate `1 / (φ μ)`), gives `∫ e^{-s r} (s r)^y / y! dGamma(r) = negBinomialReal φ⁻¹ (μ s) y`.
So `φ` is the Gamma law's squared coefficient of variation. -/
theorem integral_poissonExposureLik_gammaMeasureOfMoments {φ μ s : ℝ} (hφ : 0 < φ) (hμ : 0 < μ)
    (hs : 0 ≤ s) (y : ℕ) :
    ∫ r, MathlibExt.Biology.Omics.HierarchicalCount.poissonExposureLik s y r
        ∂gammaMeasureOfMoments μ (φ * μ ^ 2) = negBinomialReal φ⁻¹ (μ * s) y := by
  have h1 : μ ^ 2 / (φ * μ ^ 2) = φ⁻¹ := by field_simp
  have h2 : μ / (φ * μ ^ 2) = (φ * μ)⁻¹ := by field_simp
  have h := MathlibExt.Biology.Omics.HierarchicalCount.marginalLik_eq_negBinomialReal
    (inv_pos.2 hφ) (inv_pos.2 (mul_pos hφ hμ)) hs y
  rw [MathlibExt.Biology.Omics.HierarchicalCount.marginalLik] at h
  rw [gammaMeasureOfMoments, h1, h2, h]
  congr 1
  field_simp

/-! ### The conditional posterior of the dispersion -/

variable {n : ℕ}

/-- The negative binomial likelihood of one gene's counts,
`nbLikelihood y ν φ = ∏ᵢ negBinomialReal φ⁻¹ νᵢ yᵢ`. It is a product of probabilities for `φ > 0`
and `νᵢ ≥ 0`; a factor with `νᵢ = 0 < yᵢ` is `0`. For `φ ≤ 0` (so `φ⁻¹ ≤ 0`, with `0⁻¹ = 0`) it is
the formula's value outside the parameter domain. -/
def nbLikelihood (y : Fin n → ℕ) (ν : Fin n → ℝ) (φ : ℝ) : ℝ :=
  ∏ i, negBinomialReal φ⁻¹ (ν i) (y i)

/-- `logPosteriorKernel m₀ τ² y ν φ = Real.log (nbLikelihood y ν φ * logNormalPDFReal m₀ τ² φ)`.
With `Real.log 0 = 0` it is `0`, not `-∞`, wherever the product vanishes: for `φ ≤ 0`, for
`τ² = 0` (the density is then `0`), and when some `νᵢ = 0 < yᵢ`. -/
def logPosteriorKernel (m₀ : ℝ) (τ2 : ℝ≥0) (y : Fin n → ℕ) (ν : Fin n → ℝ) (φ : ℝ) : ℝ :=
  log (nbLikelihood y ν φ * logNormalPDFReal m₀ τ2 φ)

/-- The right side of Eq. (4.1) of Wu, Wang and Wu (2013) without its constant:
`∑ᵢ [log Γ(yᵢ + 1/φ) - log Γ(1/φ) - (yᵢ + 1/φ) log(1 + νᵢ φ) + yᵢ log φ]
- (log φ - m₀)² / (2 τ²) - log φ`, with `Real.log` and `Real.Gamma`. It is meant for `φ > 0` and
`τ² ≠ 0`; at `τ² = 0` the convention `x / 0 = 0` drops the quadratic penalty, and at `φ ≤ 0`
the terms take Lean's values (`Real.log x = Real.log |x|`). -/
def dispersionObjective (m₀ : ℝ) (τ2 : ℝ≥0) (y : Fin n → ℕ) (ν : Fin n → ℝ) (φ : ℝ) : ℝ :=
  ∑ i, (log (Real.Gamma (y i + φ⁻¹)) - log (Real.Gamma φ⁻¹) -
      (y i + φ⁻¹) * log (1 + ν i * φ) + y i * log φ) -
    (log φ - m₀) ^ 2 / (2 * τ2) - log φ

/-- The part of the log posterior kernel that does not depend on `φ`:
`∑ᵢ (yᵢ log νᵢ - log yᵢ!) - log √(2 π τ²)`, with `Real.log 0 = 0`: a term with `νᵢ = 0` is
`-log yᵢ!`, which is `0` when `yᵢ = 0`, and at `τ² = 0` the last term is `0`. -/
def kernelConstant (τ2 : ℝ≥0) (y : Fin n → ℕ) (ν : Fin n → ℝ) : ℝ :=
  ∑ i, (y i * log (ν i) - log ((y i).factorial : ℝ)) - log √(2 * π * τ2)

/-- The likelihood is positive when `φ > 0`, every `νᵢ ≥ 0`, and `yᵢ = 0` whenever `νᵢ = 0`. -/
theorem nbLikelihood_pos {y : Fin n → ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (hy : ∀ i, ν i = 0 → y i = 0) {φ : ℝ} (hφ : 0 < φ) : 0 < nbLikelihood y ν φ :=
  prod_pos fun i _ => negBinomialReal_pos_of_imp (inv_pos.2 hφ) (hν i) (hy i)

/-- For `φ > 0` and every `νᵢ ≥ 0` the likelihood is at most `1`, each factor being a
probability. -/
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
    log_prod (fun i _ => (negBinomialReal_pos_of_imp (inv_pos.2 hφ) (hν i) (hy i)).ne')]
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

/-- The log-normal prior reweighted by the likelihood,
`(logNormalMeasure m₀ τ²).withDensity (fun φ => ENNReal.ofReal (nbLikelihood y ν φ))`: for given
counts and means, the conditional posterior of `φ` up to normalization. -/
def unnormalizedPosterior (m₀ : ℝ) (τ2 : ℝ≥0) (y : Fin n → ℕ) (ν : Fin n → ℝ) : Measure ℝ :=
  (logNormalMeasure m₀ τ2).withDensity fun φ => ENNReal.ofReal (nbLikelihood y ν φ)

/-- **Lebesgue density of the reweighted prior.** For `τ² ≠ 0`, `unnormalizedPosterior` has
density `φ ↦ ENNReal.ofReal (nbLikelihood y ν φ * logNormalPDFReal m₀ τ² φ)` with respect to
Lebesgue measure. -/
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

/-- The number `n_c = #{j | k j = c}` of samples in group `c`. -/
def groupSize (k : Fin n → K) (c : K) : ℕ := #{j | k j = c}

/-- The plug-in group mean `μ̂_c = (∑_{k(j) = c} y_j / s_j) / n_c`; it is `0` on an empty group
(`x / 0 = 0`), and a term with `s_j = 0` is `0`. -/
def groupMeanHat (y : Fin n → ℕ) (s : Fin n → ℝ) (k : Fin n → K) (c : K) : ℝ :=
  (∑ j with k j = c, (y j : ℝ) / s j) / groupSize k c

/-- The plug-in mean `ν̂ᵢ = μ̂_{k(i)} sᵢ` of count `i`. -/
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

/-- **A zero plug-in mean forces a zero count.** With positive normalizing factors, `ν̂ᵢ = 0`
implies `yᵢ = 0`, so the plug-in means satisfy the hypothesis `νᵢ = 0 → yᵢ = 0` of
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

/-- **A shrinkage estimate.** `IsDispersionShrinkageEstimate m₀ τ² y ν φ` means `0 < φ` and
`dispersionObjective m₀ τ² y ν ψ ≤ dispersionObjective m₀ τ² y ν φ` for every `ψ > 0`. With the
plug-in means `nuHat` and estimated hyperparameters, such a `φ` is an estimate `φ̃_g` in the sense
of Wu, Wang and Wu (2013). An estimate exists when `τ² ≠ 0`, every `νᵢ ≥ 0` and `yᵢ = 0`
whenever `νᵢ = 0` (`exists_isDispersionShrinkageEstimate`); for `τ² ≠ 0` and all counts and means
zero it is unique, equal to `exp (m₀ - τ²)` (`isDispersionShrinkageEstimate_zero_iff`). The source
has `τ² > 0`: at `τ² = 0` the convention `x / 0 = 0` drops the prior term `(log φ - m₀)² / (2 τ²)`
from the objective, which is then not the source's. -/
def IsDispersionShrinkageEstimate (m₀ : ℝ) (τ2 : ℝ≥0) (y : Fin n → ℕ) (ν : Fin n → ℝ)
    (φ : ℝ) : Prop :=
  0 < φ ∧ ∀ ψ, 0 < ψ → dispersionObjective m₀ τ2 y ν ψ ≤ dispersionObjective m₀ τ2 y ν φ

/-- **An estimate is a posterior mode.** For `τ² ≠ 0`, every `νᵢ ≥ 0` and `yᵢ = 0` whenever
`νᵢ = 0`, `φ` is an estimate exactly when `φ > 0` maximizes likelihood times prior density over
all real `ψ`, the Lebesgue density of `unnormalizedPosterior`. -/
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
`νᵢ = 0`, `dispersionObjective` attains its maximum over the positive dispersions. -/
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

/-- **All counts zero: the estimate is the prior mode.** For `τ² ≠ 0`, when every count and
every mean is zero the likelihood is `1` and the unique estimate is `exp (m₀ - τ²)`, the mode of
the log-normal prior on the scale of `φ`, not its median `exp m₀`. -/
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
    exact (logNormalPDFReal_eq_mode_iff m₀ hτ).1
      (le_antisymm (logNormalPDFReal_le_mode m₀ hτ φ) hle)
  · rintro rfl
    exact ⟨exp_pos _, fun ψ hψ => (hiff ψ hψ _ (exp_pos _)).2 (logNormalPDFReal_le_mode m₀ hτ ψ)⟩

/-! ### Hyperparameters -/

section Hyper

variable {K : Type*} [DecidableEq K]

/-- The method-of-moments transform `countZ s m = (m² - m) / s²` of a count `m` with
normalizing factor `s`; it is `0` when `s = 0`. -/
def countZ (s : ℝ) (m : ℕ) : ℝ := ((m : ℝ) ^ 2 - m) / s ^ 2

/-- The method-of-moments variable `zᵢ = countZ sᵢ yᵢ = (yᵢ² - yᵢ) / sᵢ²`. -/
def crudeZ (y : Fin n → ℕ) (s : Fin n → ℝ) (i : Fin n) : ℝ := countZ (s i) (y i)

/-- The crude dispersion estimate `φ̂ = ∑ᵢ zᵢ / ∑ᵢ μ̂²_{k(i)} - 1`. It can be `≤ 0`, and it is
`-1` when every plug-in mean is `0` (`x / 0 = 0`). -/
def crudeDispersion (y : Fin n → ℕ) (s : Fin n → ℝ) (k : Fin n → K) : ℝ :=
  (∑ i, crudeZ y s i) / (∑ i, groupMeanHat y s k (k i) ^ 2) - 1

/-- **Expectation of `z`.** For `φ > 0`, `μ ≥ 0` and `s > 0`, if `Y ~ NB(size 1 / φ, mean μ s)`
then `E[countZ s Y] = μ² (φ + 1)`, as a sum over the mass function. -/
theorem hasSum_countZ {φ μ s : ℝ} (hφ : 0 < φ) (hμ : 0 ≤ μ) (hs : 0 < s) :
    HasSum (fun m : ℕ => countZ s m * negBinomialReal φ⁻¹ (μ * s) m) (μ ^ 2 * (φ + 1)) := by
  have h := (hasSum_sq_sub_mul_negBinomialReal (inv_pos.2 hφ) (mul_nonneg hμ hs.le)).div_const
    (s ^ 2)
  convert h using 1
  · funext m
    rw [countZ]
    ring
  · field_simp

omit [DecidableEq K] in
/-- **Population form of the crude moment equation.** Let each count `Yᵢ` have law
`NB(size 1 / φ, mean μ_{k(i)} sᵢ)`, with `φ > 0`, group means `μ_c ≥ 0`, factors `sᵢ > 0` and
`∑ᵢ μ²_{k(i)} ≠ 0`. In the ratio that defines `crudeDispersion`, replacing each `zᵢ` by its
expectation `∑' m, countZ sᵢ m · NB(m)` and each plug-in mean by the true group mean gives
`φ`. Only the marginal law of each count enters. This is an identity of expectations at the true
means, not unbiasedness of `crudeDispersion`, which divides random sums and uses plug-in means. -/
theorem crudeDispersion_population_moment (k : Fin n → K) (μ : K → ℝ) {s : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) (hμ : ∀ c, 0 ≤ μ c) {φ : ℝ} (hφ : 0 < φ)
    (hden : ∑ i, μ (k i) ^ 2 ≠ 0) :
    (∑ i, ∑' m : ℕ, countZ (s i) m * negBinomialReal φ⁻¹ (μ (k i) * s i) m) /
      (∑ i, μ (k i) ^ 2) - 1 = φ := by
  rw [sum_congr rfl fun i _ => (hasSum_countZ hφ (hμ (k i)) (hs i)).tsum_eq, ← sum_mul,
    mul_div_cancel_left₀ _ hden]
  ring

/-- The estimate `τ̂² = max ((iqr / 1.349)² - S̄², c₀)` from the interquartile range `iqr` of the
crude log-dispersions, the simulated baseline `S̄²` and the floor `c₀` (`0.01` in the source), all
given as inputs. -/
def tauSqHat (iqr Sbar2 c₀ : ℝ) : ℝ := max ((iqr / 1.349) ^ 2 - Sbar2) c₀

theorem le_tauSqHat (iqr Sbar2 c₀ : ℝ) : c₀ ≤ tauSqHat iqr Sbar2 c₀ := le_max_right _ _

/-- With a positive floor `c₀`, `τ̂² > 0`. -/
theorem tauSqHat_pos (iqr Sbar2 : ℝ) {c₀ : ℝ} (hc : 0 < c₀) : 0 < tauSqHat iqr Sbar2 c₀ :=
  hc.trans_le (le_tauSqHat _ _ _)

/-- **`τ̂²` as a prior variance.** With a positive floor `c₀`, `(tauSqHat iqr S̄² c₀).toNNReal` is
nonzero and its value in `ℝ` is `tauSqHat iqr S̄² c₀`: it is a valid `τ2 : ℝ≥0` with `τ2 ≠ 0`
for `logNormalMeasure`, `logNormalPDFReal` and `IsDispersionShrinkageEstimate`. -/
theorem tauSqHat_toNNReal (iqr Sbar2 : ℝ) {c₀ : ℝ} (hc : 0 < c₀) :
    (tauSqHat iqr Sbar2 c₀).toNNReal ≠ 0 ∧
      ((tauSqHat iqr Sbar2 c₀).toNNReal : ℝ) = tauSqHat iqr Sbar2 c₀ :=
  ⟨(Real.toNNReal_pos.2 (tauSqHat_pos iqr Sbar2 hc)).ne',
    Real.coe_toNNReal _ (tauSqHat_pos iqr Sbar2 hc).le⟩

end Hyper

/-! ### The Wald statistic -/

section Wald

variable {K : Type*} [DecidableEq K]

/-- The plug-in variance of the group mean `μ̂_c`:
`waldVarHat s k c μ φ = (μ ∑_{k(j) = c} s_j⁻¹ + n_c μ² φ) / n_c²`. It is `0` on an empty group
(`x / 0 = 0`), and a term with `s_j = 0` is `0` (`0⁻¹ = 0`). -/
def waldVarHat (s : Fin n → ℝ) (k : Fin n → K) (c : K) (μ φ : ℝ) : ℝ :=
  (μ * ∑ j with k j = c, (s j)⁻¹ + groupSize k c * μ ^ 2 * φ) / (groupSize k c : ℝ) ^ 2

/-- The two-group Wald statistic `waldStat μ₁ μ₂ v₁ v₂ = (μ₁ - μ₂) / √(v₁ + v₂)`, with
`Real.sqrt`. It is `0` when `v₁ + v₂ ≤ 0`, as `√x = 0` for `x ≤ 0` and `x / 0 = 0`. -/
def waldStat (μ₁ μ₂ v₁ v₂ : ℝ) : ℝ := (μ₁ - μ₂) / √(v₁ + v₂)

/-- **The plug-in Wald variance as a sum of negative binomial variance formulas.** For
`s_j > 0`, `μ ≥ 0` and `φ > 0`, an algebraic identity:
`waldVarHat s k c μ φ = (∑_{k(j) = c} v_j / s_j²) / n_c²`, where `v_j`, the second moment minus
the squared mean of the negative binomial law with size `1 / φ` and mean `μ s_j`, equals
`μ s_j + (μ s_j)² / φ⁻¹` (`variance_negBinomial`). It is an identity between these formulas and
involves no law of the counts. -/
theorem waldVarHat_eq_sum_variance (k : Fin n → K) (c : K) {s : Fin n → ℝ}
    (hs : ∀ j, 0 < s j) {μ φ : ℝ} (hμ : 0 ≤ μ) (hφ : 0 < φ) :
    waldVarHat s k c μ φ =
      (∑ j with k j = c, (∑' m : ℕ, (m : ℝ) ^ 2 * negBinomialReal φ⁻¹ (μ * s j) m -
        (∑' m : ℕ, (m : ℝ) * negBinomialReal φ⁻¹ (μ * s j) m) ^ 2) / s j ^ 2) /
        (groupSize k c : ℝ) ^ 2 := by
  simp only [variance_negBinomial (inv_pos.2 hφ) (mul_nonneg hμ (hs _).le), div_inv_eq_mul]
  rw [waldVarHat, groupSize, mul_sum]
  congr 1
  have : ∀ j ∈ ({j | k j = c} : Finset (Fin n)),
      (μ * s j + (μ * s j) ^ 2 * φ) / s j ^ 2 = μ * (s j)⁻¹ + μ ^ 2 * φ := by
    intro j _
    have := (hs j).ne'
    field_simp
  rw [sum_congr rfl this, sum_add_distrib, sum_const, nsmul_eq_mul]
  ring

/-- **Without normalization.** If every `s_j = 1` and `n_c ≠ 0`,
`waldVarHat s k c μ φ = (μ + φ μ²) / n_c`. -/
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
