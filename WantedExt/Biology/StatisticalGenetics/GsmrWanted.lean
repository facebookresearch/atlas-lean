/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Generalized summary-data-based Mendelian randomization (GSMR)

The observed single-SNP ratios use `ratioEstimate`. Their Gaussian approximation is a
separate working law, with population ratios as its center and the source's delta-method
covariance evaluated at an observed summary record. Its GLS variance and null law refer to
this fixed-covariance working experiment.

Source: Z. Zhu, Z. Zheng, F. Zhang et al., "Causal associations between risk factors and
common diseases inferred from GWAS summary data", Nature Communications (2018), Methods
("The GSMR method"). https://doi.org/10.1038/s41467-017-02317-2
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace WantedExt.Biology.StatisticalGenetics.GsmrWanted

open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization

/-- The diagonal entry of the GSMR covariance matrix for SNP `i`:
`(bY i / bX i) ^ 2 * (vX i / bX i ^ 2 + vY i / bY i ^ 2 - vX i ^ 2 / bX i ^ 4)`, where `bX`, `bY`
are the marginal effects on the exposure and the outcome and `vX`, `vY` their sampling variances,
with `x / 0 = 0`. This is the `i`-th diagonal element of `V` in Zhu et al. (2018), Methods ("The
GSMR method"), which the source writes for nonzero effects. -/
noncomputable def gsmrDiag {m : ℕ} (bX bY vX vY : Fin m → ℝ) (i : Fin m) : ℝ :=
  (ratioEstimate bX bY i) ^ 2 * (vX i / bX i ^ 2 + vY i / bY i ^ 2 - (vX i) ^ 2 / bX i ^ 4)

/-- The off-diagonal entry of the GSMR covariance matrix for SNPs `i`, `j`: writing
`q k = bY k / bX k`, it is `r i j * √(vY i * vY j) / (bX i * bX j) +
q i * q j * (r i j * √(vX i * vX j) / (bX i * bX j) - vX i * vX j / (bX i ^ 2 * bX j ^ 2))`,
where `r i j` is the reference-panel LD correlation, `bX`, `bY` the marginal effects on the exposure
and the outcome and `vX`, `vY` their sampling variances, with `x / 0 = 0` and `√t = 0` for `t < 0`.
This is the `ij`-th element of `V` in Zhu et al. (2018), Methods ("The GSMR method"), which the
source writes for nonzero effects. -/
noncomputable def gsmrOffDiag {m : ℕ} (bX bY vX vY : Fin m → ℝ) (r : Fin m → Fin m → ℝ)
    (i j : Fin m) : ℝ :=
  r i j * Real.sqrt (vY i * vY j) / (bX i * bX j)
    + ratioEstimate bX bY i * ratioEstimate bX bY j *
      (r i j * Real.sqrt (vX i * vX j) / (bX i * bX j)
        - vX i * vX j / (bX i ^ 2 * bX j ^ 2))

/-- The GSMR delta-method covariance: `gsmrDiag` on the diagonal and `gsmrOffDiag` elsewhere.
Divisions are totalized in Lean; the wanted statement requires nonzero evaluation effects. -/
noncomputable def gsmrCov {m : ℕ} (bX bY vX vY : Fin m → ℝ) (r : Fin m → Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if i = j then gsmrDiag bX bY vX vY i else gsmrOffDiag bX bY vX vY r i j

/-- The GLS estimate of the common mean, `(1ᵀ V⁻¹ 1)⁻¹ 1ᵀ V⁻¹ ρ`. -/
noncomputable def gsmrEstimate {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ) (ρ : Fin m → ℝ) : ℝ :=
  ((1 : Fin m → ℝ) ⬝ᵥ (V⁻¹ *ᵥ 1))⁻¹ * ((1 : Fin m → ℝ) ⬝ᵥ (V⁻¹ *ᵥ ρ))

/-- The fixed-covariance working variance, `(1ᵀ V⁻¹ 1)⁻¹`. -/
noncomputable def gsmrVariance {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ((1 : Fin m → ℝ) ⬝ᵥ (V⁻¹ *ᵥ 1))⁻¹

/-- The reported GSMR statistic, the squared estimate divided by its working variance. -/
noncomputable def gsmrStatistic {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ) (ρ : Fin m → ℝ) : ℝ :=
  (gsmrEstimate V ρ) ^ 2 / gsmrVariance V

/-- The GSMR estimate standardized by the square root of its working variance. -/
noncomputable def gsmrZStatistic {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ) (ρ : Fin m → ℝ) : ℝ :=
  gsmrEstimate V ρ / Real.sqrt (gsmrVariance V)

/-- The source's Gaussian delta-method working approximation to
`fun ω => ratioEstimate (bXhat ω) (bYhat ω)`. Here `βX`, `βY` are the population marginal
effects estimated by these same GWAS summaries, and `vX`, `vY` are their sampling variances.
The covariance is evaluated at `observed` and then held fixed; the mean vector consists of
the population single-SNP ratios. This defines the Gaussian working approximation rather
than asserting Gaussianity or integrability of the actual noisy-denominator ratios. No
quantitative approximation error or convergence rate is asserted. Zhu et al. (2018), Methods ("The
GSMR method"), state the approximation as `N(1 b_xy, V)`: one common causal effect `b_xy` as the
mean of every ratio, with the entries of `V` written in the population effects; here the mean is the
vector of population single-SNP ratios and `V` uses the observed estimates. -/
noncomputable def gsmrRatioApprox {m : ℕ} {Ω : Type*} (βX βY : Fin m → ℝ)
    (bXhat bYhat : Ω → Fin m → ℝ) (vX vY : Fin m → ℝ) (r : Fin m → Fin m → ℝ)
    (observed : Ω) : Measure (EuclideanSpace ℝ (Fin m)) :=
  multivariateGaussian (WithLp.toLp 2 (ratioEstimate βX βY))
    (gsmrCov (bXhat observed) (bYhat observed) vX vY r)

/-- **Generalized summary-data-based Mendelian randomization** (Zhu et al. 2018, "The GSMR
method"), with a linked summary-data and causal model.

In the population model `M`, `response x z u` is the outcome under joint interventions on exposure
`x` and SNP values `z`. `hCausal` identifies `M.coefficient` as the constant exposure effect,
`hNoPleiotropy` excludes direct SNP effects at fixed exposure, and `hObserved` links that response
to the observed population. Instrument relevance, positive genotype variances, square integrability
and independence from the residual provide the valid-instrument moment conditions. `βX`, `βY` are
the population marginal regression effects. The independent GWAS vectors estimate these effects
without bias, with the stated sampling variances and residual-LD covariances, where the LD matrix
`r` is positive semidefinite with unit diagonal.

The actual ratio vector is `R`. The modeled vector `ρ` is instead the coordinate vector in
`gsmrRatioApprox`, the explicitly defined source working approximation for those summaries.
It has a common causal mean and the displayed delta-method covariance. The same covariance
`V`, evaluated at `observed`, gives the reported estimate `gsmrEstimate V (R observed)`,
working variance `gsmrVariance V` and statistic `gsmrStatistic V (R observed)`.

The GLS mean, variance and null distribution hold in the fixed-covariance Gaussian working
experiment `W`. The chi-square law with one degree of freedom is expressed as the pushforward of
`N(0, 1)` by squaring. These laws do not assert the exact sampling distribution under `μ` of the
estimator that re-evaluates `V` at every random summary record.

Nonempty finite SNPs, nonzero exposure associations, nonzero observed evaluation effects,
and a positive semidefinite, invertible working covariance make the source formulas and
standardization meaningful. The no-pleiotropy and independence premises do not claim that
the actual ratios have expectations; the common expectation belongs to the approximation.

Conclusions: each population ratio `βY j / βX j` equals `M.coefficient`; under `W` the coordinate
vector `ρ` is Gaussian with every mean equal to `M.coefficient` and covariance matrix `V`;
`gsmrEstimate V (R observed)` minimises `c ↦ (R observed - c 1)ᵀ V⁻¹ (R observed - c 1)`;
`0 < gsmrVariance V`; under `W`, `gsmrEstimate V ρ` has mean `M.coefficient` and variance
`gsmrVariance V`; if `M.coefficient = 0`, `gsmrZStatistic V ρ` has law `N(0, 1)` and
`gsmrStatistic V ρ` has the law of the square of an `N(0, 1)` variable; and
`gsmrStatistic V x = (gsmrZStatistic V x)²` for every `x`.

Source: Z. Zhu, Z. Zheng, F. Zhang et al., "Causal associations between risk factors and
common diseases inferred from GWAS summary data", Nature Communications (2018), Methods
("The GSMR method"). https://doi.org/10.1038/s41467-017-02317-2 -/
public theorem_wanted gsmr_estimate {m : ℕ} (hm : 0 < m)
    {Ωₚ : Type*} {mΩₚ : MeasurableSpace Ωₚ} (ν : Measure Ωₚ) [IsProbabilityMeasure ν]
    (M : LinearMomentModel ν) (G : Ωₚ → Fin m → ℝ)
    (response : ℝ → (Fin m → ℝ) → Ωₚ → ℝ)
    (hCausal : ∀ x t z u, response (x + t) z u - response x z u = M.coefficient * t)
    (hNoPleiotropy : ∀ x z z' u, response x z u = response x z' u)
    (hObserved : ∀ u, M.outcome u = response (M.exposure u) (G u) u)
    (hL2G : ∀ j, MemLp (fun u => G u j) 2 ν)
    (hVarG : ∀ j, 0 < Var[fun u => G u j; ν])
    (hExogenous : ∀ j, IndepFun (fun u => G u j) M.residual ν)
    (βX βY : Fin m → ℝ)
    (hEffectX : ∀ j, βX j = cov[fun u => G u j, M.exposure; ν] / Var[fun u => G u j; ν])
    (hEffectY : ∀ j, βY j = cov[fun u => G u j, M.outcome; ν] / Var[fun u => G u j; ν])
    (hRelevance : ∀ j, βX j ≠ 0)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bXhat bYhat : Ω → Fin m → ℝ) (vX vY : Fin m → ℝ)
    (r : Matrix (Fin m) (Fin m) ℝ)
    (hReferenceLD : r.PosSemidef) (hReferenceDiag : ∀ j, r j j = 1)
    (hL2X : ∀ j, MemLp (fun ω => bXhat ω j) 2 μ)
    (hL2Y : ∀ j, MemLp (fun ω => bYhat ω j) 2 μ)
    (hIndependentSamples : IndepFun bXhat bYhat μ)
    (hSamplingMeanX : ∀ j, ∫ ω, bXhat ω j ∂μ = βX j)
    (hSamplingMeanY : ∀ j, ∫ ω, bYhat ω j ∂μ = βY j)
    (hSamplingVarX : ∀ j, Var[fun ω => bXhat ω j; μ] = vX j)
    (hSamplingVarY : ∀ j, Var[fun ω => bYhat ω j; μ] = vY j)
    (hSamplingLDX : ∀ i j, i ≠ j →
      cov[fun ω => bXhat ω i, fun ω => bXhat ω j; μ] = r i j * Real.sqrt (vX i * vX j))
    (hSamplingLDY : ∀ i j, i ≠ j →
      cov[fun ω => bYhat ω i, fun ω => bYhat ω j; μ] = r i j * Real.sqrt (vY i * vY j))
    (observed : Ω)
    (hObservedX : ∀ j, bXhat observed j ≠ 0)
    (hObservedY : ∀ j, bYhat observed j ≠ 0)
    (hCovariance : (gsmrCov (bXhat observed) (bYhat observed) vX vY r).PosSemidef)
    (hInvertible : (gsmrCov (bXhat observed) (bYhat observed) vX vY r).det ≠ 0) :
    let R : Ω → Fin m → ℝ := fun ω => ratioEstimate (bXhat ω) (bYhat ω)
    let V := gsmrCov (bXhat observed) (bYhat observed) vX vY r
    let W := gsmrRatioApprox βX βY bXhat bYhat vX vY r observed
    let ρ : EuclideanSpace ℝ (Fin m) → Fin m → ℝ := fun z i => z i
    (∀ j, ratioEstimate βX βY j = M.coefficient)
    ∧ HasGaussianLaw ρ W
    ∧ (∀ j, ∫ z, ρ z j ∂W = M.coefficient)
    ∧ (∀ i j, cov[fun z => ρ z i, fun z => ρ z j; W] = V i j)
    ∧ (∀ c : ℝ,
        ((R observed) - (fun _ => gsmrEstimate V (R observed))) ⬝ᵥ
          (V⁻¹ *ᵥ ((R observed) - (fun _ => gsmrEstimate V (R observed)))) ≤
        ((R observed) - (fun _ => c)) ⬝ᵥ (V⁻¹ *ᵥ ((R observed) - (fun _ => c))))
    ∧ 0 < gsmrVariance V
    ∧ (∫ z, gsmrEstimate V (ρ z) ∂W) = M.coefficient
    ∧ Var[fun z => gsmrEstimate V (ρ z); W] = gsmrVariance V
    ∧ (M.coefficient = 0 →
        HasLaw (fun z => gsmrZStatistic V (ρ z)) (gaussianReal 0 1) W
        ∧ HasLaw (fun z => gsmrStatistic V (ρ z))
          ((gaussianReal 0 1).map (fun t : ℝ => t ^ 2)) W)
    ∧ ∀ x : Fin m → ℝ, gsmrStatistic V x = (gsmrZStatistic V x) ^ 2

end WantedExt.Biology.StatisticalGenetics.GsmrWanted
