/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.GeneralizedLeastSquares
public import Domains.Biology.StatisticalGenetics.ProximalContamination
public import MathlibExt.Probability.Statistics.LinearModel.Sampling
public import MathlibExt.Probability.Distributions.ChiSquare
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.CDF
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

namespace WantedExt.Biology.EffectiveSampleSizeWanted

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares
open MathlibExt.Probability.Statistics.LinearModel
open MathlibExt.Biology.StatisticalGenetics.ProximalContamination

/-- The one-column design for a fixed genotype vector. -/
def genotypeDesign {ι : Type*} (w : ι → ℝ) : Matrix ι (Fin 1) ℝ :=
  fun i _ => w i

/-- The scalar estimate obtained from the repository's GLS matrix. -/
noncomputable def glsEstimate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (w y : ι → ℝ) : ℝ :=
  (glsMatrix (genotypeDesign w) V *ᵥ y) 0

/-- The covariance sandwich for the scalar GLS estimator. -/
noncomputable def samplingVariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (w : ι → ℝ) : ℝ :=
  let B := glsMatrix (genotypeDesign w) V
  (B * V * Bᵀ) 0 0

/-- The ESS multiplier as a ratio of unrelated-regression and GLS sampling variances.
This precision comparison also defines its extension to a null effect. -/
noncomputable def essMultiplier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (w : ι → ℝ) : ℝ :=
  samplingVariance 1 w / samplingVariance V w

/-- Effective sample size, obtained by multiplying the sample size by the ESS multiplier. -/
noncomputable def effectiveSampleSize {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (w : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ) * essMultiplier V w

/-- The multiplier obtained by using the unrelated-regression variance benchmark `1/N`. -/
noncomputable def benchmarkMultiplier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (w : ι → ℝ) : ℝ :=
  1 / ((Fintype.card ι : ℝ) * samplingVariance V w)

/-- The noncentrality of a scalar Wald test in terms of its effect and sampling variance. -/
noncomputable def waldNoncentrality (β v : ℝ) : ℝ := β ^ 2 / v

/-- The noncentral chi-square law with one degree of freedom and noncentrality `λ ≥ 0`,
represented as the square of a unit-variance Gaussian with mean `√λ`. -/
noncomputable def noncentralChiSquareOne (δ : ℝ) : Measure ℝ :=
  (gaussianReal (Real.sqrt δ) 1).map (fun z : ℝ => z ^ 2)

/-- **Effective sample size of a mixed-model association test.** For a nonzero fixed genotype
and known positive definite phenotype covariance, the GLS estimate has the displayed scalar
form, reciprocal-information variance, and a one-degree-of-freedom noncentral chi-square Wald
law. Its noncentrality is `β²` times genotype information, and rejection above a central
chi-square critical value has the corresponding noncentral survival probability.

The ESS multiplier is the variance ratio, hence the ratio of noncentralities for `β ≠ 0`.
Multiplying it by `N` gives ESS. Standardization `wᵀw = N` makes the unrelated-regression
benchmark `1/N` exact. Otherwise the stated relative-error bound specifies how an error in
that benchmark propagates to the multiplier; no numerical accuracy is assumed for `≈`.

For square-integrable mean-zero random genotypes, the quadratic-form expectation is exactly
the covariance trace, without coordinate independence. The trace approximation replaces
observed benchmark information by its expectation; it does not assert concentration.
The two spectral formulas describe this expectation for unrelated individuals and families.
The family formula `λ/(σa² λ + σr²)` includes zero eigenvalues; the displayed nested reciprocal
form is asserted when all eigenvalues are nonzero, as its divisions require.

The finite sample law here uses known covariance; variance components estimated by REML
and asymptotic likelihood-ratio power are not additional hypotheses of this Gaussian model.

Source: A. Ziyatdinov, J. Kim, D. Prokopenko, F. Privé, F. Laporte, P.-R. Loh, P. Kraft and
H. Aschard, "Estimating the effective sample size in association studies of quantitative
traits", G3: Genes, Genomes, Genetics (2021), jkab057, Methods Eqs. (1)–(4), (15)–(17),
(22)–(25) and Results Eqs. (26)–(30), https://doi.org/10.1093/g3journal/jkab057. -/
public theorem_wanted effective_sample_size {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (V : Matrix ι ι ℝ) (hV : V.PosDef) (w : ι → ℝ) (hw : w ≠ 0) :
    let N : ℝ := Fintype.card ι
    let q := w ⬝ᵥ (V⁻¹ *ᵥ w)
    let v := samplingVariance V w
    let vLR := samplingVariance 1 w
    (0 < q ∧ 0 < v ∧ v = 1 / q) ∧
    (∀ y : ι → ℝ,
      glsEstimate V w y = (w ⬝ᵥ (V⁻¹ *ᵥ y)) / q ∧
      mmChiSq V w y = (glsEstimate V w y) ^ 2 / v) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (β : ℝ) (Y : Ω → ι → ℝ),
      HasLaw (fun ω => WithLp.toLp 2 (Y ω))
        (multivariateGaussian (WithLp.toLp 2 (β • w)) V) μ →
      Var[fun ω => glsEstimate V w (Y ω); μ] = v ∧
      HasLaw (fun ω => mmChiSq V w (Y ω))
        (noncentralChiSquareOne (waldNoncentrality β v)) μ ∧
      waldNoncentrality β v = β ^ 2 * q ∧
      (β = 0 → HasLaw (fun ω => mmChiSq V w (Y ω)) (chiSquareMeasure 1) μ) ∧
      (∀ (YLR : Ω → ι → ℝ),
        HasLaw (fun ω => WithLp.toLp 2 (YLR ω))
          (multivariateGaussian (WithLp.toLp 2 (β • w)) 1) μ →
        Var[fun ω => olsEstimator (genotypeDesign w) (YLR ω) 0; μ] = vLR) ∧
      (∀ (α c : ℝ), 0 < α → α < 1 → cdf (chiSquareMeasure 1) c = 1 - α →
        (μ {ω | c < mmChiSq V w (Y ω)}).toReal =
          1 - cdf (noncentralChiSquareOne (waldNoncentrality β v)) c ∧
        (β = 0 → (μ {ω | c < mmChiSq V w (Y ω)}).toReal = α))) ∧
    vLR = 1 / (w ⬝ᵥ w) ∧
    (∀ β : ℝ, β ≠ 0 → essMultiplier V w =
      waldNoncentrality β v / waldNoncentrality β vLR) ∧
    essMultiplier V w = q / (w ⬝ᵥ w) ∧
    effectiveSampleSize V w = N * q / (w ⬝ᵥ w) ∧
    benchmarkMultiplier V w = q / N ∧
    (w ⬝ᵥ w = N →
      vLR = 1 / N ∧ essMultiplier V w = q / N ∧ effectiveSampleSize V w = q) ∧
    (∀ ε : ℝ, 0 ≤ ε → |N * vLR - 1| ≤ ε →
      |essMultiplier V w - q / N| ≤ ε * (q / N)) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : Ω → ι → ℝ) (S : Matrix ι ι ℝ),
      (∀ i, MemLp (fun ω => W ω i) 2 μ) →
      (∀ i, ∫ ω, W ω i ∂μ = 0) →
      (∀ i j, cov[fun ω => W ω i, fun ω => W ω j; μ] = S i j) →
      (∀ A : Matrix ι ι ℝ,
        Integrable (fun ω => W ω ⬝ᵥ (A *ᵥ W ω)) μ ∧
        (∫ ω, W ω ⬝ᵥ (A *ᵥ W ω) ∂μ) = (A * S).trace) ∧
      Integrable (fun ω => benchmarkMultiplier V (W ω)) μ ∧
      (∫ ω, benchmarkMultiplier V (W ω) ∂μ) = (V⁻¹ * S).trace / N) ∧
    (∀ (G : Matrix ι ι ℝ) (hG : G.IsHermitian) (σg σr : ℝ),
      V = σg ^ 2 • G + σr ^ 2 • (1 : Matrix ι ι ℝ) →
      (V⁻¹ * (1 : Matrix ι ι ℝ)).trace / N =
        (∑ i, (σg ^ 2 * hG.eigenvalues i + σr ^ 2)⁻¹) / N) ∧
    (∀ (K : Matrix ι ι ℝ) (hK : K.PosSemidef) (σa σr : ℝ),
      V = σa ^ 2 • K + σr ^ 2 • (1 : Matrix ι ι ℝ) →
      (V⁻¹ * K).trace / N =
        (∑ i, hK.isHermitian.eigenvalues i /
          (σa ^ 2 * hK.isHermitian.eigenvalues i + σr ^ 2)) / N ∧
      ((∀ i, hK.isHermitian.eigenvalues i ≠ 0) →
        (V⁻¹ * K).trace / N =
          (∑ i, (σa ^ 2 + σr ^ 2 / hK.isHermitian.eigenvalues i)⁻¹) / N))

end WantedExt.Biology.EffectiveSampleSizeWanted
