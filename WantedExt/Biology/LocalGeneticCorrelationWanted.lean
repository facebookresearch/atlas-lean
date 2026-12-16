/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.PolygenicRiskScore
public import WantedExt.Biology.LocalSNPHeritabilityWanted
public import Mathlib.Probability.Moments.Covariance

@[expose] public section

namespace WantedExt.Biology.LocalGeneticCorrelationWanted

open MeasureTheory
open MathlibExt.Biology.StatisticalGenetics.LDScore (IsStandardized)
open MathlibExt.Biology.StatisticalGenetics.PolygenicRiskScore (ldMatrix)

/-- The TWAS statistic zTWAS divided by the square root of the trait sample size nT times a
local trait-heritability input hTrait: zTWAS / √(nT hTrait), which is 0 when nT hTrait ≤ 0. -/
noncomputable def correlationEstimator (nT : ℕ) (hTrait zTWAS : ℝ) : ℝ :=
  zTWAS / Real.sqrt ((nT : ℝ) * hTrait)

/-- Local genetic correlation between gene expression and a trait, with its TWAS estimator.

The SNPs index a gene's cis-region (approximately 1 Mb), and effects are on standardized
phenotype scales. The expression and trait designs are standardized, with disjoint participant
sets, square-integrable residuals of zero cross-covariance, and the displayed linear phenotype
models. Equality of their in-sample LD matrices to `V` is the exact shared-LD convention used
here; `V` is invertible. Sample sizes, true local heritabilities and the expression-weight
variance used in denominators are positive.

The data consist of the true correlation and an estimator accepting any positive local
trait-heritability input. Local genetic covariance is `βGEᵀ V βT`, and true local SNP
heritabilities are the quadratic forms of the true effect vectors. With expression weights
`wGE = βHatGE`, LD-adjusted trait effects are `βHatT = V⁻¹ zT / √nT`, and the TWAS statistic
is `wGEᵀ zT / √(wGEᵀ V wGE)`. The weight quadratic form is estimated expression variance,
distinct from true expression heritability. It gives the scaled-TWAS covariance identity.
The correlation estimator is `zTWAS / √(nT hTrait)`, equivalently estimated covariance divided
by `√(hHatGE hTrait)`.

The estimation claim is stated as an exact plug-in specialization: if `βHatGE = βGE` and
`zT = √nT • V βT`, then `βHatT = βT`, estimated expression variance equals true local expression
heritability, scaled TWAS equals the true local correlation times `√hLocalT`, and the estimator
at true local trait heritability equals the true correlation. This specialization asserts no
unbiasedness or consistency for noisy effect estimates.

In practice the trait input is replaced by the variance explained by the locus's lead SNP:
for a standardized SNP with marginal effect `bLead = zT lead / √nT`, this is `bLead²`.
The lead SNP is taken to maximize the absolute GWAS z-score, allowing ties. Other positive
trait-heritability inputs, including the local-SNP heritability estimator, are covered by the
general estimator clause without assuming `localSNPHeritability_unbiased`.

Source: N. Mancuso, H. Shi, P. Goddard et al., "Integrating gene expression with summary
association statistics to identify genes associated with 30 complex traits", American Journal
of Human Genetics 100 (2017), 473–487, Material and Methods, "Estimating Genetic Correlation
of Expression and Complex Traits from Summary Data" and "Genetic Correlation between Traits
at the Level of Predicted Expression", https://doi.org/10.1016/j.ajhg.2017.01.031. -/
public def_wanted localGeneticCorrelation
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (nGE nT p : ℕ) (hnGE : 0 < nGE) (hnT : 0 < nT)
    (sampleGE : Fin nGE ↪ ι) (sampleT : Fin nT ↪ ι)
    (hNonoverlap : Disjoint (Set.range sampleGE) (Set.range sampleT))
    (XGE : Matrix (Fin nGE) (Fin p) ℝ) (XT : Matrix (Fin nT) (Fin p) ℝ)
    (hXGE : IsStandardized XGE) (hXT : IsStandardized XT)
    (V : Matrix (Fin p) (Fin p) ℝ)
    (hLDGE : ldMatrix XGE = V) (hLDT : ldMatrix XT = V) (hV : V.det ≠ 0)
    (βGE βT : Fin p → ℝ)
    (εGE yGE : Fin nGE → Ω → ℝ) (εT yT : Fin nT → Ω → ℝ)
    (hεGE : ∀ i, MemLp (εGE i) 2 μ) (hεT : ∀ i, MemLp (εT i) 2 μ)
    (hNoiseCov : ∀ i j, ProbabilityTheory.covariance (εGE i) (εT j) μ = 0)
    (hModelGE : ∀ i ω, yGE i ω = XGE.mulVec βGE i + εGE i ω)
    (hModelT : ∀ i ω, yT i ω = XT.mulVec βT i + εT i ω)
    (hGE : 0 < V.toQuadraticForm' βGE) (hT : 0 < V.toQuadraticForm' βT)
    (βHatGE wGE zT : Fin p → ℝ) (hWeights : wGE = βHatGE)
    (hWeightVariance : 0 < V.toQuadraticForm' wGE) :
    let hLocalGE := V.toQuadraticForm' βGE
    let hLocalT := V.toQuadraticForm' βT
    let cLocal := dotProduct βGE (V.mulVec βT)
    let βHatT := (Real.sqrt (nT : ℝ))⁻¹ • (V⁻¹).mulVec zT
    let hHatGE := V.toQuadraticForm' wGE
    let cHat := dotProduct βHatGE (V.mulVec βHatT)
    let zTWAS := dotProduct wGE zT / Real.sqrt hHatGE
    { result : ℝ × ({ hTrait : ℝ // 0 < hTrait } → ℝ) //
      result.1 = cLocal / Real.sqrt (hLocalGE * hLocalT) ∧
      zTWAS / Real.sqrt (nT : ℝ) = cHat / Real.sqrt hHatGE ∧
      (∀ (hTrait : ℝ) (hPositive : 0 < hTrait),
        result.2 ⟨hTrait, hPositive⟩ = correlationEstimator nT hTrait zTWAS ∧
        result.2 ⟨hTrait, hPositive⟩ = cHat / Real.sqrt (hHatGE * hTrait)) ∧
      (βHatGE = βGE → zT = Real.sqrt (nT : ℝ) • V.mulVec βT →
        βHatT = βT ∧ hHatGE = hLocalGE ∧
        zTWAS / Real.sqrt (nT : ℝ) = result.1 * Real.sqrt hLocalT ∧
        result.2 ⟨hLocalT, hT⟩ = result.1) ∧
      (∀ (lead : Fin p) (bLead : ℝ),
        (∀ j, |zT j| ≤ |zT lead|) →
        bLead = zT lead / Real.sqrt (nT : ℝ) →
        ∀ (hPositive : 0 < bLead ^ 2),
          result.2 ⟨bLead ^ 2, hPositive⟩ =
            zTWAS / Real.sqrt ((nT : ℝ) * bLead ^ 2)) }

end WantedExt.Biology.LocalGeneticCorrelationWanted
