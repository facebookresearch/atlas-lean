/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.PseudobulkGammaPoisson
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasureVariance

/-!
# Negative binomial model of microbiome counts

Let `K` be the number of reads assigned to taxon `i` in sample `j`, let `s > 0` be the size
factor of sample `j`, let `μ > 0` be the mean relative abundance of taxon `i` and let `φ ≥ 0` be
its dispersion. In the gamma–Poisson model the rate `Λ` has the gamma law with shape `1 / φ` and
scale `φ μ` (the point mass at `μ` when `φ = 0`), and given `Λ = x` the count `K` is Poisson with
mean `s x`. This file defines the rate law `rateLaw μ φ` and the count law `countLaw s μ φ`.

## Main results

* `isProbabilityMeasure_rateLaw`, `integral_id_rateLaw`, `variance_id_rateLaw`: for `μ > 0` and
  `φ ≥ 0` the rate law is a probability measure with mean `μ` and variance `φ μ²`.
* `isProbabilityMeasure_countLaw`: for every `s`, `μ > 0` and `φ ≥ 0` the count law is a
  probability measure.
* `countLaw_eq_negBinomialMeasure`: for `s ≥ 0`, `μ > 0` and `φ > 0` the count is negative
  binomial with size `1 / φ` and mean `s μ`.
* `countLaw_zero_dispersion`: for every `s` and `μ`, at `φ = 0` the count law is the Poisson law
  `Po(max (s μ) 0)`.
* `integral_countLaw`, `variance_countLaw`: for `s ≥ 0`, `μ > 0` and `φ ≥ 0`, `E[K] = s μ` and
  `Var[K] = s μ + φ s² μ²`.
* `integral_proportion`, `variance_proportion`: for `s > 0`, `μ > 0` and `φ ≥ 0` the proportion
  `K / s` has mean `μ` and variance `μ / s + φ μ²`.
* `variance_proportion_strictAntiOn`: for `μ > 0` and `φ ≥ 0` the variance of `K / s` strictly
  decreases in `s` on `(0, ∞)`, so size factors that differ give proportions whose variances
  differ.
* `tendsto_variance_proportion_atTop`, `not_tendsto_variance_proportion_zero`: for `μ > 0` and
  `φ ≥ 0` the variance of `K / s` tends to `φ μ²` as `s → ∞`; for `μ > 0` and `φ > 0` it does not
  tend to `0`.

## Implementation notes

The gamma stage is `Domains.Biology.Omics.PseudobulkGammaPoisson.subjectLaw φ μ` (shape `φ⁻¹`,
scale `μ φ`) and the Poisson stage is `PseudobulkGammaPoisson.subjectPoissonKernel s`, which sends
a rate `x` to `Po(max (s x) 0)`. The negative binomial law is
`PseudobulkGammaPoisson.negBinomialMeasure_eq_comp`, the rate moments are
`PseudobulkGammaPoisson.integral_id_subjectLaw` and `PseudobulkGammaPoisson.variance_id_subjectLaw`,
and the count moments are `ProbabilityTheory.integral_negBinomialMeasure`,
`ProbabilityTheory.variance_natCast_negBinomialMeasure` and the Poisson moments
`ProbabilityTheory.integral_natCast_poissonMeasure` and
`ProbabilityTheory.variance_natCast_poissonMeasure`.

## References

* P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
  inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, Equation (1)
  and the variance formula after it; Statistical motivation; Results/Discussion,
  https://doi.org/10.1371/journal.pcbi.1003531.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace Domains.Biology.Omics.MicrobiomeCountModel

/-- **Gamma rate law of a taxon.** For mean relative abundance `μ` and dispersion `φ`,
`rateLaw μ φ` is the point mass at `μ` when `φ = 0`, and otherwise the gamma law with shape
`1 / φ` and scale `φ μ`: `PseudobulkGammaPoisson.subjectLaw φ μ`, which is Mathlib's
`gammaMeasure φ⁻¹ (μ * φ)⁻¹` with rate `(μ φ)⁻¹`. The model takes `μ > 0` and `φ ≥ 0`; in Lean
`0⁻¹ = 0`.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, second paragraph
(Gamma–Poisson hierarchical model) and Equation (1), https://doi.org/10.1371/journal.pcbi.1003531.
-/
def rateLaw (μ φ : ℝ) : Measure ℝ :=
  if φ = 0 then Measure.dirac μ else PseudobulkGammaPoisson.subjectLaw φ μ

/-- **Count law of the gamma–Poisson microbiome model.** For size factor `s` of a sample, mean
relative abundance `μ` and dispersion `φ` of a taxon, `countLaw s μ φ` is the law of the read
count `K`: draw a rate `x` from `rateLaw μ φ`, then draw `K` from the Poisson law
`Po(max (s x) 0)`, the kernel `PseudobulkGammaPoisson.subjectPoissonKernel s`. It is
`PseudobulkGammaPoisson.subjectPoissonKernel s ∘ₘ rateLaw μ φ`. The model takes `s > 0`,
`μ > 0` and `φ ≥ 0`.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, second paragraph
(Gamma–Poisson hierarchical model) and Equation (1), https://doi.org/10.1371/journal.pcbi.1003531.
-/
def countLaw (s μ φ : ℝ) : Measure ℕ :=
  PseudobulkGammaPoisson.subjectPoissonKernel s ∘ₘ rateLaw μ φ

/-- **The gamma rate law is a probability measure.** For mean relative abundance `μ > 0` and
dispersion `φ ≥ 0`, `rateLaw μ φ` is a probability measure.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, second paragraph
(Gamma–Poisson hierarchical model), https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem isProbabilityMeasure_rateLaw {μ φ : ℝ} (hμ : 0 < μ) (hφ : 0 ≤ φ) :
    IsProbabilityMeasure (rateLaw μ φ) := by
  unfold rateLaw
  split_ifs with h
  · infer_instance
  · exact PseudobulkGammaPoisson.isProbabilityMeasure_subjectLaw (lt_of_le_of_ne hφ (Ne.symm h)) hμ

/-- **Mean of the gamma rate.** For mean relative abundance `μ > 0` and dispersion `φ ≥ 0`, the
rate law `rateLaw μ φ` has mean `E[Λ] = μ`.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, Equation (1)
(`μ_i` is the mean proportion of a feature), https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem integral_id_rateLaw {μ φ : ℝ} (hμ : 0 < μ) (hφ : 0 ≤ φ) :
    ∫ x, x ∂rateLaw μ φ = μ := by
  unfold rateLaw
  split_ifs with h
  · simp
  · exact PseudobulkGammaPoisson.integral_id_subjectLaw (lt_of_le_of_ne hφ (Ne.symm h)) hμ

/-- **Variance of the gamma rate.** For mean relative abundance `μ > 0` and dispersion `φ ≥ 0`,
the rate law `rateLaw μ φ` has variance `Var[Λ] = φ μ²`.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, Equation (1) and
the variance formula after it, https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem variance_id_rateLaw {μ φ : ℝ} (hμ : 0 < μ) (hφ : 0 ≤ φ) :
    Var[id; rateLaw μ φ] = φ * μ ^ 2 := by
  unfold rateLaw
  split_ifs with h
  · rw [variance_dirac, h, zero_mul]
  · exact PseudobulkGammaPoisson.variance_id_subjectLaw (lt_of_le_of_ne hφ (Ne.symm h)) hμ

/-- **The count law is a probability measure.** For every size factor `s`, mean relative
abundance `μ > 0` and dispersion `φ ≥ 0`, `countLaw s μ φ` is a probability measure.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, second paragraph
(Gamma–Poisson hierarchical model), https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem isProbabilityMeasure_countLaw (s : ℝ) {μ φ : ℝ} (hμ : 0 < μ) (hφ : 0 ≤ φ) :
    IsProbabilityMeasure (countLaw s μ φ) := by
  have := isProbabilityMeasure_rateLaw hμ hφ
  unfold countLaw
  infer_instance

/-- **The count is negative binomial.** For size factor `s ≥ 0`, mean relative abundance `μ > 0`
and dispersion `φ > 0`, the count law `countLaw s μ φ` is the negative binomial law with size
`1 / φ` and mean `s μ`, `negBinomialMeasure φ⁻¹ (s * μ)`.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, Equation (1),
https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem countLaw_eq_negBinomialMeasure {s μ φ : ℝ} (hs : 0 ≤ s) (hμ : 0 < μ) (hφ : 0 < φ) :
    countLaw s μ φ = negBinomialMeasure φ⁻¹ (s * μ) := by
  rw [countLaw, rateLaw, ite_eq_right hφ.ne',
    PseudobulkGammaPoisson.negBinomialMeasure_eq_comp hφ hμ hs]

/-- **Zero dispersion gives a Poisson count.** For every size factor `s` and mean relative
abundance `μ`, the count law with dispersion `φ = 0` is the Poisson law
`Po(Real.toNNReal (s * μ))`, with parameter `max (s μ) 0`.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, the sentence
after Equation (1) (the negative binomial distribution becomes Poisson when `φ = 0`),
https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem countLaw_zero_dispersion (s μ : ℝ) :
    countLaw s μ 0 = poissonMeasure (Real.toNNReal (s * μ)) := by
  rw [countLaw, rateLaw, ite_eq_left rfl]
  exact Measure.dirac_bind (Kernel.measurable _) μ

/-- **Mean of the count.** For size factor `s ≥ 0`, mean relative abundance `μ > 0` and
dispersion `φ ≥ 0`, the count has mean `E[K] = s μ`.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, Equation (1),
https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem integral_countLaw {s μ φ : ℝ} (hs : 0 ≤ s) (hμ : 0 < μ) (hφ : 0 ≤ φ) :
    ∫ k, (k : ℝ) ∂countLaw s μ φ = s * μ := by
  rcases hφ.eq_or_lt with rfl | hφ
  · rw [countLaw_zero_dispersion, integral_natCast_poissonMeasure,
      Real.coe_toNNReal _ (mul_nonneg hs hμ.le)]
  · rw [countLaw_eq_negBinomialMeasure hs hμ hφ,
      integral_negBinomialMeasure (inv_pos.2 hφ) (mul_nonneg hs hμ.le)]

/-- **Variance of the count.** For size factor `s ≥ 0`, mean relative abundance `μ > 0` and
dispersion `φ ≥ 0`, the count has variance `Var[K] = s μ + φ s² μ²`.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, the variance
formula after Equation (1), https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem variance_countLaw {s μ φ : ℝ} (hs : 0 ≤ s) (hμ : 0 < μ) (hφ : 0 ≤ φ) :
    Var[fun k : ℕ => (k : ℝ); countLaw s μ φ] = s * μ + φ * s ^ 2 * μ ^ 2 := by
  rcases hφ.eq_or_lt with rfl | hφ
  · rw [countLaw_zero_dispersion, variance_natCast_poissonMeasure,
      Real.coe_toNNReal _ (mul_nonneg hs hμ.le)]
    ring
  · rw [countLaw_eq_negBinomialMeasure hs hμ hφ,
      variance_natCast_negBinomialMeasure (inv_pos.2 hφ) (mul_nonneg hs hμ.le)]
    field_simp

/-- **Mean of the observed proportion.** For size factor `s > 0`, mean relative abundance `μ > 0`
and dispersion `φ ≥ 0`, the proportion `K / s` has mean `E[K / s] = μ`.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, Equation (1)
(`s_j` is a linear scaling factor and `μ_i` the mean proportion),
https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem integral_proportion {s μ φ : ℝ} (hs : 0 < s) (hμ : 0 < μ) (hφ : 0 ≤ φ) :
    ∫ k, (k : ℝ) / s ∂countLaw s μ φ = μ := by
  rw [integral_div, integral_countLaw hs.le hμ hφ, mul_div_cancel_left₀ μ hs.ne']

/-- **Variance of the observed proportion.** For size factor `s > 0`, mean relative abundance
`μ > 0` and dispersion `φ ≥ 0`, the proportion `K / s` has variance
`Var[K / s] = μ / s + φ μ²`.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, the variance
formula after Equation (1), and Statistical motivation (variance of a proportion estimate),
https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem variance_proportion {s μ φ : ℝ} (hs : 0 < s) (hμ : 0 < μ) (hφ : 0 ≤ φ) :
    Var[fun k : ℕ => (k : ℝ) / s; countLaw s μ φ] = μ / s + φ * μ ^ 2 := by
  have h : (fun k : ℕ => (k : ℝ) / s) = fun k : ℕ => s⁻¹ * (k : ℝ) := by
    funext k
    rw [div_eq_inv_mul]
  rw [h, variance_const_mul s⁻¹ (fun k : ℕ => (k : ℝ)), variance_countLaw hs.le hμ hφ]
  field_simp

/-- **Heteroscedasticity of proportions.** For mean relative abundance `μ > 0` and dispersion
`φ ≥ 0`, the variance `Var[K / s] = μ / s + φ μ²` of the proportion under `countLaw s μ φ` is
strictly decreasing in the size factor `s` on `(0, ∞)`.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Statistical motivation
(unequal variances of proportions across library sizes, called heteroscedasticity),
https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem variance_proportion_strictAntiOn {μ φ : ℝ} (hμ : 0 < μ) (hφ : 0 ≤ φ) :
    StrictAntiOn (fun s => Var[fun k : ℕ => (k : ℝ) / s; countLaw s μ φ]) (Set.Ioi 0) := by
  intro s hs t ht hst
  have hs' : 0 < s := Set.mem_Ioi.mp hs
  have ht' : 0 < t := Set.mem_Ioi.mp ht
  dsimp only
  rw [variance_proportion hs' hμ hφ, variance_proportion ht' hμ hφ]
  have : μ / t < μ / s := div_lt_div_of_pos_left hμ hs' hst
  linarith

/-- **Limit of the proportion variance.** For mean relative abundance `μ > 0` and dispersion
`φ ≥ 0`, the variance of the proportion `K / s` under `countLaw s μ φ` tends to `φ μ²` as the
size factor `s` tends to `∞`.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, the variance
formula after Equation (1), https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem tendsto_variance_proportion_atTop {μ φ : ℝ} (hμ : 0 < μ) (hφ : 0 ≤ φ) :
    Tendsto (fun s => Var[fun k : ℕ => (k : ℝ) / s; countLaw s μ φ]) atTop
      (𝓝 (φ * μ ^ 2)) := by
  have h : Tendsto (fun s : ℝ => μ / s + φ * μ ^ 2) atTop (𝓝 (0 + φ * μ ^ 2)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  rw [zero_add] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [variance_proportion hs hμ hφ]

/-- **The proportion variance does not vanish.** For mean relative abundance `μ > 0` and
dispersion `φ > 0`, the variance of the proportion `K / s` under `countLaw s μ φ` does not tend
to `0` as the size factor `s` tends to `∞`.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, the variance
formula after Equation (1), and Results/Discussion (overdispersion, `φ > 0`),
https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem not_tendsto_variance_proportion_zero {μ φ : ℝ} (hμ : 0 < μ) (hφ : 0 < φ) :
    ¬ Tendsto (fun s => Var[fun k : ℕ => (k : ℝ) / s; countLaw s μ φ]) atTop (𝓝 0) := by
  intro h
  have h₁ := tendsto_nhds_unique (tendsto_variance_proportion_atTop hμ hφ.le) h
  have h₂ : 0 < φ * μ ^ 2 := by positivity
  linarith

end Domains.Biology.Omics.MicrobiomeCountModel
