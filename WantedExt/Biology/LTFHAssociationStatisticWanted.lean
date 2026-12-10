/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.PosteriorGeneticLiability
public import Domains.Biology.StatisticalGenetics.AssociationTests.CochranArmitage
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.LTFHAssociationStatisticWanted

open MeasureTheory ProbabilityTheory Filter Finset
open MathlibExt.Probability.Statistics.SampleCorrelation
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability
open WantedExt.Biology.StatisticalGenetics.PosteriorGeneticLiabilityWanted
open scoped Topology ENNReal

/-- The LT-FH statistic `N r²`: `N` times the squared sample correlation (`sampleCorrSq`)
of the genotype scores `g` and the posterior mean genetic liabilities `ε` of the first `N`
individuals. -/
noncomputable def ltFhStat (g ε : ℕ → ℝ) (N : ℕ) : ℝ :=
  N * sampleCorrSq g ε N

/-- The LT-FH p-value: the probability that a chi-square variable with one degree of freedom
exceeds the LT-FH statistic `ltFhStat g ε N`. -/
noncomputable def ltFhPValue (g ε : ℕ → ℝ) (N : ℕ) : ℝ≥0∞ :=
  chiSquareSurvival 1 (ltFhStat g ε N)

/-- Gaussian regression log likelihood with the intercept profiled as
`mean(ε) - β mean(g)` and the variance held at its null maximum-likelihood estimate.
The phenotype is continuous; no Gaussian sampling assumption is needed for the algebraic
score-statistic identity. A statistical interpretation requires positive sample variances. -/
noncomputable def nullProfileLogLikelihood (g ε : ℕ → ℝ) (N : ℕ) (β : ℝ) : ℝ :=
  let σ2 := sampleMean (fun m => (ε m - sampleMean ε N) ^ 2) N;
  -(N : ℝ) / 2 * Real.log (2 * Real.pi * σ2) -
    (∑ m ∈ range N, ((ε m - sampleMean ε N) - β * (g m - sampleMean g N)) ^ 2) /
      (2 * σ2)

/-- The Gaussian regression score statistic `U² / I`, evaluated under the zero-slope null,
using the derivative and negative second derivative of the profiled log likelihood. -/
noncomputable def regressionScoreStat (g ε : ℕ → ℝ) (N : ℕ) : ℝ :=
  (deriv (nullProfileLogLikelihood g ε N) 0) ^ 2 /
    (-deriv (deriv (nullProfileLogLikelihood g ε N)) 0)

/-- Observe the offspring's case status and omit all family-history observations. -/
def statusOnlyConfiguration (n : ℕ) (z : Bool) : StatusConfiguration n :=
  (fun i => if i = 0 then some z else none, none)

/-- **LT-FH association statistic and reduction to case-control GWAS.**
For the first `N` genotyped individuals, use their posterior mean genetic liabilities as a
continuous phenotype and compare `N r²` with a chi-square reference law with one degree of
freedom. The reference tail is a calibration choice, not an exact finite-sample null law.
The stated asymptotic calibration assumes i.i.d. pairs, independence under the null,
square integrability, and positive population variances. Related individuals and adjusted
analyses require their own calibration.

For a nonempty sample with positive genotype and phenotype variances, the statistic is the
Gaussian regression score test with a fitted intercept and the variance estimated under
the null using divisor `N`. It generalizes the Cochran–Armitage trend test by allowing a
continuous phenotype. Squared correlation is unchanged by any affine phenotype map with
nonzero slope. For `0 < h2 < 1`, with only the offspring's case status observed in the existing
family liability model, the posterior table is `a + b z`, where `z` is the case indicator,
`K = prevalence t`, `a = -h2 φ(t) / (1 - K)` and
`b = h2 φ(t) (1 / K + 1 / (1 - K)) > 0`. Consequently LT-FH equals the existing
Cochran–Armitage statistic. Finite identities use the existing zero-variance convention.
Covariates such as principal components, or BOLT-LMM applied to the posterior phenotype,
are optional extensions of this unadjusted statistic.

Source: M. L. A. Hujoel, S. Gazal, P.-R. Loh, N. Patterson and A. L. Price,
“Liability threshold modeling of case-control status and family history of disease increases
association power”, Nature Genetics 52 (2020), 541–547, Results (“Overview of methods”,
“Simulations”) and Methods (“LT-FH association statistic”),
https://doi.org/10.1038/s41588-020-0613-6. -/
public theorem_wanted ltFhStat_score_test_reduction (g ε : ℕ → ℝ) (N : ℕ) :
    ltFhStat g ε N = N * sampleCorrSq g ε N ∧
    ltFhPValue g ε N = chiSquareMeasure 1 (Set.Ioi (ltFhStat g ε N)) ∧
    (0 < N →
      0 < sampleMean (fun m => g m ^ 2) N - sampleMean g N ^ 2 →
      0 < sampleMean (fun m => ε m ^ 2) N - sampleMean ε N ^ 2 →
      ltFhStat g ε N = regressionScoreStat g ε N) ∧
    (∀ a b : ℝ, b ≠ 0 →
      sampleCorrSq g (fun m => a + b * ε m) N = sampleCorrSq g ε N) ∧
    (∀ (n : ℕ) (h2 t : ℝ), 0 < h2 → h2 < 1 →
      ∀ S : ℕ → Fin 3 × Bool,
      let a := -(h2 * thresholdDensity t) / (1 - prevalence t)
      let b := h2 * thresholdDensity t * (1 / prevalence t + 1 / (1 - prevalence t))
      let ε₀ := fun m => posteriorTable n h2 t (statusOnlyConfiguration n (S m).2)
      let g₀ := fun m => MathlibExt.Biology.StatisticalGenetics.CochranArmitage.score (S m).1
      let z := fun m => MathlibExt.Biology.StatisticalGenetics.CochranArmitage.caseInd (S m).2
      0 < b ∧
      (∀ m, ε₀ m = a + b * z m) ∧
      ltFhStat g₀ ε₀ N = N * sampleCorrSq g₀ z N ∧
      ltFhStat g₀ ε₀ N =
        MathlibExt.Biology.StatisticalGenetics.CochranArmitage.caStat
          (fun m (_ : Unit) => S m) N ()) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → ℝ × ℝ),
      iIndepFun X P →
      (∀ m, IdentDistrib (X m) (X 0) P P) →
      IndepFun (fun ω => (X 0 ω).1) (fun ω => (X 0 ω).2) P →
      MemLp (fun ω => (X 0 ω).1) 2 P →
      MemLp (fun ω => (X 0 ω).2) 2 P →
      0 < Var[fun ω => (X 0 ω).1; P] →
      0 < Var[fun ω => (X 0 ω).2; P] →
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Z : Ω' → ℝ), HasLaw Z (chiSquareMeasure 1) P' →
      TendstoInDistribution
        (fun M ω => ltFhStat (fun m => (X m ω).1) (fun m => (X m ω).2) M)
        atTop Z (fun _ => P) P')

end WantedExt.Biology.StatisticalGenetics.LTFHAssociationStatisticWanted
