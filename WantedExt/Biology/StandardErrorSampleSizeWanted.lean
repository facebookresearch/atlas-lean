/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Domains.Biology.StatisticalGenetics.PolygenicTransmission
public import MathlibExt.Probability.Statistics.MidpointMedian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Probability.Moments.Covariance

/-! # Standard-error versus sample-size diagnostic for GWAS meta-analysis -/

@[expose] public section

namespace WantedExt.Biology.StandardErrorSampleSizeWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open Domains.Biology.StatisticalGenetics
open scoped InnerProductSpace

/-- `actual` is within relative tolerance `δ` of `reference`:
`(1 - δ) * reference ≤ actual ≤ (1 + δ) * reference` (used here with `reference > 0`). -/
def RelativeClose (δ actual reference : ℝ) : Prop :=
  (1 - δ) * reference ≤ actual ∧ actual ≤ (1 + δ) * reference

/-- **The SE–N diagnostic for quantitative-trait GWAS meta-analysis.**
For fixed designs, the least-squares normal equations and nonzero residualized genotype give
`SE² = var(β̂) = errorVariance / ∑ᵢ residualᵢ²`. Errors are square-integrable, uncorrelated and
homoscedastic; Gaussianity is unnecessary. The intercept belongs to the adjustment subspace.
The numerator is regression error variance and may be zero, including for an exact fit.

Here the three informal approximations are quantified by a common `0 ≤ δ < 1`:
error variance is relatively close to phenotype variance, residual genotype sum of squares to
variant sample size times genotype variance, and variant sample size to the study maximum.
`phenotypeVariance > 0` is shared across studies using the same phenotype transformation and
least-squares analysis; with covariates it denotes the covariate-adjusted phenotype variance.
The resulting multiplicative variance bounds are `L = (1-δ)/(1+δ)²` and
`U = (1+δ)/(1-δ)²`. Positive-scaling equivariance and monotonicity of the midpoint median give
the median-SE bounds, the normalized equation (1), and the inverse-median-SE line bounds.
Medians are `Multiset.midpointMedian` of the samples, and the allele count is
`PolygenicTransmission.alleleCount`, read as a real number.
At `δ = 0` these are exact equalities, with origin-passing slope
`1 / (c * sqrt phenotypeVariance)`.

The Hardy–Weinberg refinement uses `offspring` and its product law `offspring_apply`:
unimputed allele-count variance is `2*p*(1-p)`, with `p` the smaller allele frequency,
giving equation (2) whenever the supplied genotype variances are those offspring variances.
No nonlinear commutation with the median is assumed. Positive genotype variances exclude
monomorphic variants in this refinement.

`c > 0` is a supplied reference for platform, imputation panel and ancestry; each study's
median inverse genotype standard deviation must agree with it for calibration. An off-band
point implies failure of calibration or at least one quantified approximation, conditional on
the fixed-design moment model. It does not identify a unique cause. The source lists
phenotypic variance, minor allele frequencies, imputation quality, effective versus stated
sample size, a different statistical test, and a misspecified transformation or regression model
as possible causes.
Recomputing a separate reference per study can conceal frequency-distribution discrepancies;
imputed dosage variances need not equal the unimputed Hardy–Weinberg variances.

Source: T. W. Winkler et al., "Quality control and conduct of genome-wide association
meta-analyses", Nature Protocols 9 (2014), 1192–1212, SE–N plot, Steps 19–20,
Equations (1)–(2) and Table 3, https://doi.org/10.1038/nprot.2014.071. -/
public theorem_wanted standardError_sampleSize_diagnostic
    (s m : ℕ) (hm : 0 < m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Fin s → ℕ) (n : Fin s → Fin m → ℕ)
    (hN : ∀ k, 0 < N k) (hn : ∀ k j, 0 < n k j)
    (hmaximum : ∀ k j, n k j ≤ N k)
    (hattained : ∀ k, ∃ j, n k j = N k)
    (x r : (k : Fin s) → (j : Fin m) → EuclideanSpace ℝ (Fin (n k j)))
    (V : (k : Fin s) → (j : Fin m) →
      Submodule ℝ (EuclideanSpace ℝ (Fin (n k j))))
    (hintercept : ∀ k j, WithLp.toLp 2 (fun _ : Fin (n k j) => (1 : ℝ)) ∈ V k j)
    (hresidual : ∀ k j, r k j = x k j - (V k j).starProjection (x k j))
    (hidentifiable : ∀ k j, r k j ≠ 0)
    (signal : (k : Fin s) → (j : Fin m) → EuclideanSpace ℝ (Fin (n k j)))
    (ε Y fit : (k : Fin s) → (j : Fin m) → Ω → EuclideanSpace ℝ (Fin (n k j)))
    (βhat : Fin s → Fin m → Ω → ℝ)
    (hmodel : ∀ k j ω, Y k j ω = signal k j + ε k j ω)
    (hfit : ∀ k j ω, fit k j ω ∈ V k j)
    (hnormal : ∀ k j ω, Y k j ω - fit k j ω - βhat k j ω • x k j ∈
      (V k j ⊔ Submodule.span ℝ {x k j})ᗮ)
    (errorVariance genotypeVariance : Fin s → Fin m → ℝ)
    (hL2 : ∀ k j i, MemLp (fun ω => ε k j ω i) 2 μ)
    (hcov : ∀ k j i l,
      covariance (fun ω => ε k j ω i) (fun ω => ε k j ω l) μ =
        if i = l then errorVariance k j else 0)
    (hgenotype : ∀ k j, 0 < genotypeVariance k j)
    (phenotypeVariance c δ : ℝ)
    (hphenotype : 0 < phenotypeVariance) (hc : 0 < c)
    (hδ : 0 ≤ δ) (hδlt : δ < 1) :
    let q := fun k j => ∑ i : Fin (n k j), (r k j i) ^ 2
    let se := fun k j => Real.sqrt (variance (βhat k j) μ)
    let medianSE := fun k => Multiset.midpointMedian ((List.ofFn (se k) : List ℝ) : Multiset ℝ)
    let studyC := fun k => Multiset.midpointMedian
      ((List.ofFn (fun j => (Real.sqrt (genotypeVariance k j))⁻¹) : List ℝ) : Multiset ℝ)
    let L := (1 - δ) / (1 + δ) ^ 2
    let U := (1 + δ) / (1 - δ) ^ 2
    (∀ k j,
      (∀ ω, βhat k j ω = (∑ i : Fin (n k j), r k j i * Y k j ω i) / q k j) ∧
      (se k j) ^ 2 = variance (βhat k j) μ ∧
      variance (βhat k j) μ = errorVariance k j / q k j) ∧
    (∀ G : PMF (Bool × Bool),
      let p := min (gamete G true).toReal (gamete G false).toReal
      variance (fun g => (PolygenicTransmission.alleleCount g : ℝ)) (offspring G).toMeasure =
        2 * p * (1 - p)) ∧
    (∀ k (G : Fin m → PMF (Bool × Bool)),
      (∀ j, genotypeVariance k j =
        variance (fun g => (PolygenicTransmission.alleleCount g : ℝ)) (offspring (G j)).toMeasure) →
      let p := fun j => min (gamete (G j) true).toReal (gamete (G j) false).toReal
      studyC k = Multiset.midpointMedian
        ((List.ofFn (fun j => (Real.sqrt (2 * p j * (1 - p j)))⁻¹) : List ℝ) : Multiset ℝ)) ∧
    ∀ k,
      let calibrated := studyC k = c ∧ ∀ j,
        RelativeClose δ (errorVariance k j) phenotypeVariance ∧
        RelativeClose δ (q k j) ((n k j : ℝ) * genotypeVariance k j) ∧
        RelativeClose δ (n k j : ℝ) (N k : ℝ)
      let onBand :=
        (c * Real.sqrt phenotypeVariance)⁻¹ * Real.sqrt (N k) / Real.sqrt U ≤
          (medianSE k)⁻¹ ∧
        (medianSE k)⁻¹ ≤
          (c * Real.sqrt phenotypeVariance)⁻¹ * Real.sqrt (N k) / Real.sqrt L
      (calibrated →
        (∀ j, L * (phenotypeVariance / ((N k : ℝ) * genotypeVariance k j)) ≤
            (se k j) ^ 2 ∧
          (se k j) ^ 2 ≤ U * (phenotypeVariance / ((N k : ℝ) * genotypeVariance k j))) ∧
        (Real.sqrt L * Real.sqrt (phenotypeVariance / N k) * c ≤ medianSE k ∧
          medianSE k ≤ Real.sqrt U * Real.sqrt (phenotypeVariance / N k) * c) ∧
        (Real.sqrt (N k) / Real.sqrt U ≤ c * Real.sqrt phenotypeVariance / medianSE k ∧
          c * Real.sqrt phenotypeVariance / medianSE k ≤ Real.sqrt (N k) / Real.sqrt L) ∧
        onBand ∧
        (δ = 0 →
          medianSE k = Real.sqrt (phenotypeVariance / N k) * c ∧
          c * Real.sqrt phenotypeVariance / medianSE k = Real.sqrt (N k) ∧
          (medianSE k)⁻¹ = (c * Real.sqrt phenotypeVariance)⁻¹ * Real.sqrt (N k))) ∧
      (¬ onBand → studyC k ≠ c ∨ ∃ j,
        ¬ RelativeClose δ (errorVariance k j) phenotypeVariance ∨
        ¬ RelativeClose δ (q k j) ((n k j : ℝ) * genotypeVariance k j) ∨
        ¬ RelativeClose δ (n k j : ℝ) (N k : ℝ))

end WantedExt.Biology.StandardErrorSampleSizeWanted
