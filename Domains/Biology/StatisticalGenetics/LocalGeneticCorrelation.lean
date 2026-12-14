/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.PolygenicRiskScore
public import Mathlib.Probability.Moments.Covariance

/-!
# Local genetic correlation between gene expression and a trait

For the SNPs of a gene's cis-region, `localGeneticCorrelation` gives the true local genetic
correlation between expression and a trait and an estimator of it from a TWAS statistic. The
inputs are standardized expression and trait genotype designs on disjoint sets of participants,
of sizes $n_{GE} > 0$ and $n_T > 0$, whose in-sample LD matrices both equal an invertible matrix
$V$; true effect vectors $\beta_{GE}$ and $\beta_T$ with positive local heritabilities
$h_{GE} = \beta_{GE}^\top V \beta_{GE}$ and $h_T = \beta_T^\top V \beta_T$; residuals, random
variables on a probability space, that are square-integrable with zero cross-covariance, and the
linear phenotype models $y = X \beta + \varepsilon$ of the two designs; estimated expression
effects $\hat\beta_{GE}$, expression weights $w_{GE} = \hat\beta_{GE}$ with
$\hat h_{GE} = w_{GE}^\top V w_{GE} > 0$, and trait z-scores $z_T$.

With $\hat\beta_T = V^{-1} z_T / \sqrt{n_T}$, $\hat c = \hat\beta_{GE}^\top V \hat\beta_T$ and
$z_{\mathrm{TWAS}} = w_{GE}^\top z_T / \sqrt{\hat h_{GE}}$, the value is the correlation
$\rho = \beta_{GE}^\top V \beta_T / \sqrt{h_{GE} h_T}$ together with, for each positive input
$h$, the estimate $z_{\mathrm{TWAS}} / \sqrt{n_T h}$ (`correlationEstimator`), which equals
$\hat c / \sqrt{\hat h_{GE} h}$; and $z_{\mathrm{TWAS}} / \sqrt{n_T} = \hat c / \sqrt{\hat h_{GE}}$.
If $\hat\beta_{GE} = \beta_{GE}$ and $z_T = \sqrt{n_T}\, V \beta_T$, then $\hat\beta_T = \beta_T$,
$\hat h_{GE} = h_{GE}$, $z_{\mathrm{TWAS}} / \sqrt{n_T} = \rho \sqrt{h_T}$, and the estimate at
$h = h_T$ is $\rho$. For an index $\ell$ maximizing $|z_{T, j}|$ and
$b = z_{T, \ell} / \sqrt{n_T}$ with $b^2 > 0$, the estimate at the lead-SNP input $h = b^2$ is
$z_{\mathrm{TWAS}} / \sqrt{n_T b^2}$.

## Implementation notes

The covariance identity uses $V V^{-1} = 1$ and the plug-in specialization $V^{-1} V = 1$, both
from $\det V \ne 0$. The square roots split as $\sqrt{x y} = \sqrt{x} \sqrt{y}$ for $x \ge 0$,
which holds for $n_T$, $\hat h_{GE}$ and $h_{GE}$.
-/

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
The construction does not use that the residuals are taken under a probability measure, that the
expression sample size is positive, that the participant sets are disjoint, that the designs are
standardized, that their in-sample LD matrices equal `V`, that the residuals are square-integrable
with zero cross-covariance, or the two phenotype models; the statement keeps them as part of the
model.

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
public noncomputable def localGeneticCorrelation
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [_hμ : IsProbabilityMeasure μ]
    (nGE nT p : ℕ) (_hnGE : 0 < nGE) (hnT : 0 < nT)
    (sampleGE : Fin nGE ↪ ι) (sampleT : Fin nT ↪ ι)
    (_hNonoverlap : Disjoint (Set.range sampleGE) (Set.range sampleT))
    (XGE : Matrix (Fin nGE) (Fin p) ℝ) (XT : Matrix (Fin nT) (Fin p) ℝ)
    (_hXGE : IsStandardized XGE) (_hXT : IsStandardized XT)
    (V : Matrix (Fin p) (Fin p) ℝ)
    (_hLDGE : ldMatrix XGE = V) (_hLDT : ldMatrix XT = V) (hV : V.det ≠ 0)
    (βGE βT : Fin p → ℝ)
    (εGE yGE : Fin nGE → Ω → ℝ) (εT yT : Fin nT → Ω → ℝ)
    (_hεGE : ∀ i, MemLp (εGE i) 2 μ) (_hεT : ∀ i, MemLp (εT i) 2 μ)
    (_hNoiseCov : ∀ i j, ProbabilityTheory.covariance (εGE i) (εT j) μ = 0)
    (_hModelGE : ∀ i ω, yGE i ω = XGE.mulVec βGE i + εGE i ω)
    (_hModelT : ∀ i ω, yT i ω = XT.mulVec βT i + εT i ω)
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
            zTWAS / Real.sqrt ((nT : ℝ) * bLead ^ 2)) } :=
  -- The model hypotheses and the instance with a leading underscore are part of the statement
  -- but not used by the construction; the unused-variables and unused-arguments linters flag
  -- each such name.
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.2 hV
  have hsqrtT : Real.sqrt (nT : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hnT)).ne'
  have hcHat : dotProduct βHatGE (V.mulVec ((Real.sqrt (nT : ℝ))⁻¹ • (V⁻¹).mulVec zT)) =
      (Real.sqrt (nT : ℝ))⁻¹ * dotProduct wGE zT := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hWeights]
  ⟨(dotProduct βGE (V.mulVec βT) /
      Real.sqrt (V.toQuadraticForm' βGE * V.toQuadraticForm' βT),
    fun h => correlationEstimator nT h.1
      (dotProduct wGE zT / Real.sqrt (V.toQuadraticForm' wGE))), by
    refine ⟨rfl, ?_, fun hTrait hPositive => ⟨rfl, ?_⟩, fun hβ hz => ?_, fun _ _ _ _ _ => rfl⟩
    · rw [hcHat]
      ring
    · change correlationEstimator nT hTrait _ = _
      rw [correlationEstimator, hcHat, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_mul hWeightVariance.le]
      ring
    · subst hz
      rw [hWeights, hβ]
      have hsGE : Real.sqrt (V.toQuadraticForm' βGE) ≠ 0 := (Real.sqrt_pos.2 hGE).ne'
      have hsT : Real.sqrt (V.toQuadraticForm' βT) ≠ 0 := (Real.sqrt_pos.2 hT).ne'
      refine ⟨?_, rfl, ?_, ?_⟩
      · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
          Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hsqrtT, one_smul]
      · change _ / _ / _ = _ / _ * _
        rw [dotProduct_smul, smul_eq_mul, Real.sqrt_mul hGE.le]
        field_simp
      · change correlationEstimator nT _ _ = _
        rw [correlationEstimator, dotProduct_smul, smul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul hGE.le]
        field_simp⟩

end WantedExt.Biology.LocalGeneticCorrelationWanted
