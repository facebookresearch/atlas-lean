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
public import Domains.Biology.StatisticalGenetics.SibPairHasemanElstonWald

@[expose] public section

namespace WantedExt.Biology.EffectiveSampleSizeWanted

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares
open MathlibExt.Probability.Statistics.LinearModel
open MathlibExt.Biology.StatisticalGenetics.ProximalContamination
open WantedExt.Biology.SibPairHasemanElstonWanted (waldNoncentrality)

/-- The `ι × 1` design matrix whose single column is the genotype vector `w`. -/
def genotypeDesign {ι : Type*} (w : ι → ℝ) : Matrix ι (Fin 1) ℝ :=
  fun i _ => w i

/-- The generalized least-squares estimate of the effect of the genotype vector `w` on the
phenotype vector `y` under the covariance `V`: the single entry of
`glsMatrix (genotypeDesign w) V *ᵥ y`. -/
noncomputable def glsEstimate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (w y : ι → ℝ) : ℝ :=
  (glsMatrix (genotypeDesign w) V *ᵥ y) 0

/-- The GLS sampling variance `(B V Bᵀ)₀₀` of the scalar estimate, where `B` is the GLS matrix of
the one-column design `w` under `V`. -/
noncomputable def samplingVariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (w : ι → ℝ) : ℝ :=
  let B := glsMatrix (genotypeDesign w) V
  (B * V * Bᵀ) 0 0

/-- The ESS multiplier `samplingVariance 1 w / samplingVariance V w`: the unrelated-regression
sampling variance (identity covariance, unit residual variance) divided by the GLS sampling
variance under `V`. -/
noncomputable def essMultiplier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (w : ι → ℝ) : ℝ :=
  samplingVariance 1 w / samplingVariance V w

/-- The effective sample size: the number of individuals `N` times the ESS multiplier. -/
noncomputable def effectiveSampleSize {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (w : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ) * essMultiplier V w

/-- The ESS multiplier with the unrelated-regression sampling variance replaced by the benchmark
`1/N`, where `N` is the number of individuals: `(1/N) / samplingVariance V w`. -/
noncomputable def benchmarkMultiplier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (w : ι → ℝ) : ℝ :=
  1 / ((Fintype.card ι : ℝ) * samplingVariance V w)

/-- The noncentral chi-square law with one degree of freedom and noncentrality `δ`: the law of
the square of a unit-variance Gaussian with mean `√δ`. A negative `δ` gives the central law, as
`√δ = 0` there. -/
noncomputable def noncentralChiSquareOne (δ : ℝ) : Measure ℝ :=
  (gaussianReal (Real.sqrt δ) 1).map (fun z : ℝ => z ^ 2)

/-- **Effective sample size of a mixed-model association test.** Let `V` be a positive definite
covariance on a nonempty finite set of `N` individuals and `w ≠ 0` a fixed genotype vector, and
write `q = wᵀV⁻¹w`, `v` for the GLS sampling variance and `vLR` for the sampling variance with
identity covariance. Then `q > 0` and `v = 1/q > 0`, and for every phenotype vector `y` the GLS
estimate is `wᵀV⁻¹y / q` and the mixed-model statistic is the square of the estimate divided by
`v`. For a phenotype `Y ∼ N(βw, V)`, with no intercept or covariates, the estimate has variance
`v`, the statistic has the noncentral `χ²₁` law with noncentrality `β²/v = β²q` (the central
`χ²₁` law when `β = 0`), and for `0 < α < 1` and the central `χ²₁` critical value `c` with
`F_{χ²₁}(c) = 1 - α` the statistic exceeds `c` with probability `1 - F_{χ²₁(β²/v)}(c)`, which is
`α` when `β = 0`; for `Y_LR ∼ N(βw, I)` the least-squares estimate has variance `vLR`.

Further `vLR = 1/(wᵀw)`; the ESS multiplier `vLR/v` equals the ratio of the two noncentralities
for every `β ≠ 0` and equals `q/(wᵀw)`, the effective sample size is `Nq/(wᵀw)`, and the
benchmark multiplier is `q/N`. If `wᵀw = N`, then `vLR = 1/N`, the multiplier is `q/N` and the
effective sample size is `q`; if `|N vLR - 1| ≤ ε` with `ε ≥ 0`, then the multiplier is within
`ε q/N` of `q/N`. For a random genotype `W` with square-integrable, mean-zero coordinates and
covariance matrix `S`, `E[WᵀAW] = tr(AS)` for every matrix `A`, and the benchmark multiplier of
`W` is integrable with mean `tr(V⁻¹S)/N`. If `V = σg²G + σr²I` with `G` symmetric with
eigenvalues `λᵢ`, then `tr(V⁻¹)/N = N⁻¹ ∑ᵢ (σg²λᵢ + σr²)⁻¹`; if `V = σa²K + σr²I` with `K`
positive semidefinite with eigenvalues `λᵢ`, then `tr(V⁻¹K)/N = N⁻¹ ∑ᵢ λᵢ/(σa²λᵢ + σr²)`, which
is `N⁻¹ ∑ᵢ (σa² + σr²/λᵢ)⁻¹` when every `λᵢ` is nonzero.

Source: A. Ziyatdinov, J. Kim, D. Prokopenko, F. Privé, F. Laporte, P.-R. Loh, P. Kraft and
H. Aschard, "Estimating the effective sample size in association studies of quantitative
traits", G3: Genes, Genomes, Genetics (2021), jkab057, Methods Eqs. (1)–(4), (15)–(17),
(22)–(25) and Results Eqs. (26)–(30), https://doi.org/10.1093/g3journal/jkab057. The source does
not prove the relative-error bound or the form of the family trace with zero eigenvalues. -/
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
