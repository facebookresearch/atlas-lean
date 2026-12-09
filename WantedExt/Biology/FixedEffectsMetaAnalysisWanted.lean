/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.DerSimonianLaird
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.FixedEffectsMetaAnalysisWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MetaAnalysis
open WantedExt.Probability.Statistics.DerSimonianLairdWanted

/-- For fixed `τsq`, the standard error is the square root of the sum of `wᵢ² (vᵢ + τsq)`, where
`wᵢ` are the normalized inverse-total-variance weights. -/
noncomputable def standardError {k : ℕ} (v : Fin k → ℝ) (τsq : ℝ) : ℝ :=
  Real.sqrt (∑ i, inverseVarianceWeights (fun j => v j + τsq) i ^ 2 * (v i + τsq))

/-- The pooled estimate divided by its standard error, with `τsq = 0` for fixed effects and the
fixed plug-in value for random effects. -/
noncomputable def zStatistic {k : ℕ} (v : Fin k → ℝ) (τsq : ℝ) (x : Fin k → ℝ) : ℝ :=
  pooledEstimate v τsq x / standardError v τsq

/-- The product over studies of the Gaussian densities at the observed effects `x i`, with common
mean `m` and variance `(v i + τsq).toNNReal`. -/
noncomputable def gaussianLikelihood {k : ℕ} (v : Fin k → ℝ) (τsq : ℝ)
    (x : Fin k → ℝ) (m : ℝ) : ℝ :=
  ∏ i, gaussianPDFReal m (Real.toNNReal (v i + τsq)) (x i)

/-- Likelihood ratio for mean zero against nonzero means, with the same plug-in variance
under both hypotheses. A supremum allows the unrestricted maximizer to equal zero. -/
noncomputable def likelihoodRatio {k : ℕ} (v : Fin k → ℝ) (τsq : ℝ)
    (x : Fin k → ℝ) : ℝ :=
  gaussianLikelihood v τsq x 0 /
    sSup (gaussianLikelihood v τsq x '' {m : ℝ | m ≠ 0})

/-- Conventional two-sided standard-normal tail probability for an observed z statistic. -/
noncomputable def twoSidedPValue (z : ℝ) : ℝ :=
  (gaussianReal 0 1).real {u : ℝ | z ^ 2 ≤ u ^ 2}

/-- Fixed-effects inverse-variance meta-analysis of finitely many independent normal study
estimates with common mean and known positive sampling variances is a likelihood-ratio test
of mean zero against a nonzero mean. Its pooled estimate is the inverse-variance average,
its standard error is the inverse square root of the total inverse variance, its z statistic
is standard normal under the null, and minus twice the log likelihood ratio is its square.

The same algebra holds for the conventional random-effects statistic when a nonnegative
estimated between-study variance is held fixed under both hypotheses. With equal sampling
variances the pooled estimates agree; the random-effects standard error is at least the
fixed-effects standard error, its squared z statistic is at most the fixed-effects squared z
statistic, and its conventional two-sided p-value is at least the fixed-effects p-value. This
ordering can fail for unequal variances: estimates `(1, -4)` and variances `(1, 4)` have
DerSimonian–Laird estimate `10`, fixed-effects z statistic zero, and random-effects squared z
statistic `18/77`.

The finite, nonempty study family and strictly positive variances are the Gaussian model's
background conditions. Deterministic clauses apply to every observation vector; the null-law
clause separately quantifies the independent Gaussian study model. No exact null law is
asserted for a data-dependent random-effects statistic.

Source: B. Han and E. Eskin, "Random-effects model aimed at discovering associations in
meta-analysis of genome-wide association studies", Am. J. Hum. Genet. 88 (2011), 586–598,
Material and Methods, "FE Approach", "RE Approach", and "RE Assumes Heterogeneity under the
Null Hypothesis", Equations (3)–(5), https://doi.org/10.1016/j.ajhg.2011.04.014.

The cited sections do not give the numerical example with estimates `(1, -4)` and variances
`(1, 4)`; it is a separate clause of this wanted statement. -/
public theorem_wanted fixedEffects_likelihoodRatio (k : ℕ) (hk : 0 < k)
    (v : Fin k → ℝ) (hv : ∀ i, 0 < v i) (x : Fin k → ℝ) :
    (∀ τsq : ℝ, 0 ≤ τsq →
      pooledEstimate v τsq x =
        (∑ i, (v i + τsq)⁻¹ * x i) / (∑ i, (v i + τsq)⁻¹) ∧
      standardError v τsq = (Real.sqrt (∑ i, (v i + τsq)⁻¹))⁻¹ ∧
      zStatistic v τsq x =
        (∑ i, (v i + τsq)⁻¹ * x i) / Real.sqrt (∑ i, (v i + τsq)⁻¹) ∧
      IsMaxOn (gaussianLikelihood v τsq x) Set.univ (pooledEstimate v τsq x) ∧
      sSup (gaussianLikelihood v τsq x '' {m : ℝ | m ≠ 0}) =
        gaussianLikelihood v τsq x (pooledEstimate v τsq x) ∧
      -2 * Real.log (likelihoodRatio v τsq x) =
        (∑ i, x i ^ 2 / (v i + τsq)) -
          (∑ i, (x i - pooledEstimate v τsq x) ^ 2 / (v i + τsq)) ∧
      (∑ i, x i ^ 2 / (v i + τsq)) -
          (∑ i, (x i - pooledEstimate v τsq x) ^ 2 / (v i + τsq)) =
        zStatistic v τsq x ^ 2) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Fin k → Ω → ℝ) (m : ℝ),
      (∀ i, HasLaw (X i) (gaussianReal m (Real.toNNReal (v i))) P) →
      iIndepFun X P → m = 0 →
      HasLaw (fun ω => zStatistic v 0 (fun i => X i ω)) (gaussianReal 0 1) P) ∧
    (∀ τsq : ℝ, 0 ≤ τsq → (∃ s2 : ℝ, ∀ i, v i = s2) →
      pooledEstimate v τsq x = pooledEstimate v 0 x ∧
      standardError v 0 ≤ standardError v τsq ∧
      zStatistic v τsq x ^ 2 ≤ zStatistic v 0 x ^ 2 ∧
      twoSidedPValue (zStatistic v 0 x) ≤ twoSidedPValue (zStatistic v τsq x)) ∧
    (let v₂ : Fin 2 → ℝ := ![1, 4]
     let x₂ : Fin 2 → ℝ := ![1, -4]
     dlEstimator v₂ x₂ = 10 ∧
       zStatistic v₂ 0 x₂ = 0 ∧
       zStatistic v₂ (dlEstimator v₂ x₂) x₂ ^ 2 = 18 / 77 ∧
       twoSidedPValue (zStatistic v₂ (dlEstimator v₂ x₂) x₂) <
         twoSidedPValue (zStatistic v₂ 0 x₂))

end WantedExt.Biology.FixedEffectsMetaAnalysisWanted
