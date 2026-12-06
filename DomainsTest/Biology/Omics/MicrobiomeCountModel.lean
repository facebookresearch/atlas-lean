/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.MicrobiomeCountModel
public import MathlibExt.Probability.Distributions.GammaMoments

/-!
# Tests for `Domains.Biology.Omics.MicrobiomeCountModel`

The definitions are tested by unfolding them at size factor `s = 2`, mean relative abundance
`μ = 3` and dispersion `φ = 1 / 2`, where the rate law is the gamma law with shape `2` and rate
`2 / 3` (scale `3 / 2`), with mean `3` and variance `9 / 2`. Unfolding the count law and the
gamma–Poisson mixture `PseudobulkGammaPoisson.negBinomialMeasure_eq_comp` gives the zero class
`(2 / 8)² = 1 / 16`, which differs from the Poisson zero class `e^{-6}` with the same mean `6`.
At `φ = 0` the count law unfolds to the Poisson law with mean `6`, whose zero class `e^{-6}`
differs from the zero class `e^{-3}` of size factor `1`. The theorems are tested at the same
parameters: `E[K] = 6`, `Var[K] = 24`, `E[K / 2] = 3`, `Var[K / 2] = 6`, `Var[K / 4] = 21 / 4`,
and the limit `9 / 2` of the proportion variance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open Domains.Biology.Omics.MicrobiomeCountModel

namespace DomainsTest.Biology.Omics.MicrobiomeCountModel

/-- **Rate law at `μ = 3` and `φ = 1 / 2`.** Unfolding `rateLaw 3 (1 / 2)` gives the gamma law
with shape `2` and rate `2 / 3`, that is scale `3 / 2`.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, Equation (1),
https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem rateLaw_three_half : rateLaw 3 (1 / 2) = gammaMeasure 2 (2 / 3) := by
  rw [rateLaw, ite_eq_right (by norm_num), Domains.Biology.Omics.PseudobulkGammaPoisson.subjectLaw]
  norm_num

/-- **Rate law at zero dispersion.** Unfolding `rateLaw 3 0` gives the point mass at `3`. -/
example : rateLaw 3 0 = Measure.dirac 3 := by
  rw [rateLaw, ite_eq_left rfl]

/-- **Rate law at negative dispersion, unfolded.** At `μ = 1` and `φ = -1` the formula is the
gamma formula with shape `-1` and rate `-1`. -/
example : rateLaw 1 (-1) = gammaMeasure (-1) (-1) := by
  rw [rateLaw, ite_eq_right (by norm_num), Domains.Biology.Omics.PseudobulkGammaPoisson.subjectLaw]
  norm_num

/-- **Moments of the rate law, unfolded.** At `μ = 3` and `φ = 1 / 2` the gamma law with shape
`2` and rate `2 / 3` has mean `3` and variance `9 / 2`; the variance is not `0`, the variance of
the point mass at `3`. -/
example : ∫ x, x ∂rateLaw 3 (1 / 2) = 3 ∧ Var[id; rateLaw 3 (1 / 2)] = 9 / 2 ∧
    Var[id; rateLaw 3 (1 / 2)] ≠ Var[id; Measure.dirac (3 : ℝ)] := by
  rw [rateLaw_three_half, integral_id_gammaMeasure (by norm_num) (by norm_num),
    variance_id_gammaMeasure (by norm_num) (by norm_num), variance_dirac]
  norm_num

/-- **Count law at zero dispersion, unfolded.** At `s = 2`, `μ = 3` and `φ = 0` the count law is
the Poisson law `Po(6)`.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, Equation (1),
https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem countLaw_two_three_zero : countLaw 2 3 0 = poissonMeasure 6 := by
  rw [countLaw, rateLaw, ite_eq_left rfl, Measure.dirac_bind (Kernel.measurable _),
    Domains.Biology.Omics.PseudobulkGammaPoisson.subjectPoissonKernel, Kernel.comap_apply,
    poissonMeasureKernel_apply]
  congr 1
  exact NNReal.eq (by rw [Real.coe_toNNReal _ (by norm_num)]; norm_num)

/-- **Size factor scales the Poisson mean.** At `s = 2`, `μ = 3` and `φ = 0` the zero class is
`e^{-6}`, not the zero class `e^{-3}` of size factor `1`. -/
example : (countLaw 2 3 0).real {0} = exp (-6) ∧ (countLaw 2 3 0).real {0} ≠ exp (-3) := by
  have h : (countLaw 2 3 0).real {0} = exp (-6) := by
    rw [countLaw_two_three_zero, poissonMeasure_real_singleton]
    norm_num
  refine ⟨h, ?_⟩
  rw [h]
  exact (exp_lt_exp.2 (by norm_num)).ne

/-- **Zero class of the overdispersed count, unfolded.** At `s = 2`, `μ = 3` and `φ = 1 / 2` the
count `0` has mass `1 / 16`: unfolding gives `subjectPoissonKernel 2 ∘ₘ subjectLaw (1 / 2) 3`,
the negative binomial law with size `2` and mean `6`, whose zero class is `(2 / 8)²`.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, Equation (1),
https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem countLaw_zero_class : (countLaw 2 3 (1 / 2)).real {0} = 1 / 16 := by
  rw [countLaw, rateLaw, ite_eq_right (by norm_num),
    ← Domains.Biology.Omics.PseudobulkGammaPoisson.negBinomialMeasure_eq_comp (by norm_num)
      (by norm_num) (by norm_num),
    show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num,
    negBinomialMeasure_real_singleton (by norm_num) (by norm_num), negBinomialReal_zero,
    Real.rpow_two]
  norm_num

/-- **The overdispersed count is not Poisson.** At `s = 2`, `μ = 3` and `φ = 1 / 2` the zero
class `1 / 16` exceeds the zero class `e^{-6}` of the Poisson law with the same mean `6`. -/
example : (countLaw 2 3 (1 / 2)).real {0} ≠ (poissonMeasure 6).real {0} := by
  rw [countLaw_zero_class, poissonMeasure_real_singleton]
  have h : (4 : ℝ) < exp 3 := by linarith [add_one_lt_exp (by norm_num : (3 : ℝ) ≠ 0)]
  have hprod : exp (-6) * (exp 3 * exp 3) = 1 := by
    rw [← exp_add, ← exp_add]
    norm_num
  have : exp (-6) < 1 / 16 := by nlinarith [exp_pos (-6), exp_pos 3]
  norm_num at this ⊢
  linarith

/-- **The count is negative binomial.** At `s = 2`, `μ = 3` and `φ = 1 / 2` the count law is
`NB(2, 6)`, whose zero class `(2 / 8)² = 1 / 16` matches the unfolded value. -/
example : countLaw 2 3 (1 / 2) = negBinomialMeasure 2 6 ∧
    (negBinomialMeasure 2 6).real {0} = (countLaw 2 3 (1 / 2)).real {0} := by
  have h : countLaw 2 3 (1 / 2) = negBinomialMeasure 2 6 := by
    rw [countLaw_eq_negBinomialMeasure (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  refine ⟨h, ?_⟩
  rw [countLaw_zero_class, negBinomialMeasure_real_singleton (by norm_num) (by norm_num),
    negBinomialReal_zero, Real.rpow_two]
  norm_num

/-- **Zero dispersion theorem.** `countLaw_zero_dispersion` agrees with the unfolded Poisson law
at `s = 2`, `μ = 3`. -/
example : countLaw 2 3 0 = poissonMeasure (Real.toNNReal 6) := by
  rw [countLaw_zero_dispersion]
  norm_num

/-- **Rate moments through the theorems.** At `μ = 3` and `φ = 1 / 2` the rate has mean `3` and
variance `9 / 2`. -/
example : ∫ x, x ∂rateLaw 3 (1 / 2) = 3 ∧ Var[id; rateLaw 3 (1 / 2)] = 9 / 2 := by
  rw [integral_id_rateLaw (by norm_num) (by norm_num),
    variance_id_rateLaw (by norm_num) (by norm_num)]
  norm_num

/-- **Count moments.** At `s = 2`, `μ = 3` and `φ = 1 / 2` the count has mean `6` and variance
`6 + (1 / 2) · 4 · 9 = 24`, not the Poisson variance `6`; at `φ = 0` the variance is `6`. -/
example : ∫ k, (k : ℝ) ∂countLaw 2 3 (1 / 2) = 6 ∧
    Var[fun k : ℕ => (k : ℝ); countLaw 2 3 (1 / 2)] = 24 ∧
    Var[fun k : ℕ => (k : ℝ); countLaw 2 3 (1 / 2)] ≠ 6 ∧
    Var[fun k : ℕ => (k : ℝ); countLaw 2 3 0] = 6 := by
  rw [integral_countLaw (by norm_num) (by norm_num) (by norm_num),
    variance_countLaw (by norm_num) (by norm_num) (by norm_num),
    variance_countLaw (by norm_num) (by norm_num) le_rfl]
  norm_num

/-- **Proportion moments.** At `s = 2`, `μ = 3` and `φ = 1 / 2` the proportion `K / 2` has mean
`3` and variance `3 / 2 + 9 / 2 = 6`; at `s = 4` its variance is `3 / 4 + 9 / 2 = 21 / 4`. -/
example : ∫ k, (k : ℝ) / 2 ∂countLaw 2 3 (1 / 2) = 3 ∧
    Var[fun k : ℕ => (k : ℝ) / 2; countLaw 2 3 (1 / 2)] = 6 ∧
    Var[fun k : ℕ => (k : ℝ) / 4; countLaw 4 3 (1 / 2)] = 21 / 4 := by
  rw [integral_proportion (by norm_num) (by norm_num) (by norm_num),
    variance_proportion (by norm_num) (by norm_num) (by norm_num),
    variance_proportion (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- **Heteroscedasticity.** At `μ = 3` and `φ = 1 / 2` the proportion variance at size factor
`4` is strictly smaller than at size factor `2`. -/
example : Var[fun k : ℕ => (k : ℝ) / 4; countLaw 4 3 (1 / 2)] <
    Var[fun k : ℕ => (k : ℝ) / 2; countLaw 2 3 (1 / 2)] :=
  variance_proportion_strictAntiOn (μ := 3) (φ := 1 / 2) (by norm_num) (by norm_num)
    (Set.mem_Ioi.2 (by norm_num)) (Set.mem_Ioi.2 (by norm_num)) (by norm_num)

/-- **Large libraries.** At `μ = 3` and `φ = 1 / 2` the proportion variance tends to `9 / 2` and
not to `0`; at `φ = 0` it tends to `0`. -/
example :
    Tendsto (fun s => Var[fun k : ℕ => (k : ℝ) / s; countLaw s 3 (1 / 2)]) atTop (𝓝 (9 / 2)) ∧
    ¬ Tendsto (fun s => Var[fun k : ℕ => (k : ℝ) / s; countLaw s 3 (1 / 2)]) atTop (𝓝 0) ∧
    Tendsto (fun s => Var[fun k : ℕ => (k : ℝ) / s; countLaw s 3 0]) atTop (𝓝 0) := by
  refine ⟨?_, not_tendsto_variance_proportion_zero (by norm_num) (by norm_num), ?_⟩
  · have h := tendsto_variance_proportion_atTop (μ := 3) (φ := 1 / 2) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  · have h := tendsto_variance_proportion_atTop (μ := 3) (φ := 0) (by norm_num) le_rfl
    simpa using h

end DomainsTest.Biology.Omics.MicrobiomeCountModel
