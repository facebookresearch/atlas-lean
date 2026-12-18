/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.LiabilityThresholdScore
public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.Statistics.LinearModel.CoefficientT
public import MathlibExt.Probability.Statistics.LinearModel.NestedF
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Correlation form of single-SNP regression tests

For `n` samples, let `g ∈ ℝⁿ` be the expression of one gene (or any quantitative trait) and `s ∈ ℝⁿ`
the genotype of one SNP, with the linear model `g = α 1 + β s + ε`, `ε ∼ N(0, σ² I)`, and let `r`
be the sample correlation of `g` and `s`. The statements use the library's least-squares API:
`olsEstimator`, `residualMatrix` (the residual-maker `1 - Z (Zᵀ Z)⁻¹ Zᵀ`), `rssDesign`,
`coefficientTStatistic` (the textbook `t` statistic of one coefficient), `nestedFStatistic`, the
simple design `designMatrix s = [1 | s]` and the sample correlation `sampleCorrelation`. The exact
Student `t` law of `coefficientTStatistic` on `n - p` degrees of freedom under Gaussian errors, for
any full-rank design, is already proved (`hasLaw_coefficientTStatistic`); in particular `t` has a
`t_{n-2}` null distribution in the simple regression. A design is a matrix with the `n` samples as
rows; the intercept is a column of ones.

The page's remark that, in a full scan, the matrix product costs about
`2 × genes × SNPs × n` operations independent of the number of covariates, and that `p`-values need
only be computed for the pairs above the threshold, is not stated.

Source: A. A. Shabalin, "Matrix eQTL: ultra fast eQTL analysis via large matrix operations",
Bioinformatics 28 (2012), Sections 3.1–3.4, <https://doi.org/10.1093/bioinformatics/bts163>.
-/

@[expose] public section

namespace WantedExt.Biology.SNPRegressionCorrelationFormWanted

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Probability.FiniteProbability (designMatrix)
open MathlibExt.Probability.Statistics.LinearModel
open WantedExt.Biology.LiabilityThresholdScoreWanted (sampleCorrelation)

/-- The uncentred cosine `u · v / √((u · u) (v · v))` of two vectors (the correlation of the
residuals of the page when the intercept is not among the projected regressors).

Source: derived here; not a statement of the source (Shabalin (2012), Sections 3.2 and 3.4,
<https://doi.org/10.1093/bioinformatics/bts163>, speaks of the correlation of the residuals). -/
noncomputable def cosine {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  (u ⬝ᵥ v) / Real.sqrt ((u ⬝ᵥ u) * (v ⬝ᵥ v))

/-- **Correlation form of single-SNP regression tests** (Shabalin).

1. (Equivalent statistics, Section 3.1.) For `n ≥ 3`, a non-constant genotype `s`, a non-constant
   gene and `|r| < 1`, the `t` statistic of the genotype coefficient in the simple regression for
   `H₀ : β = 0` is `t = r √((n - 2) / (1 - r²))`; the nested `F` statistic of the simple
   regression against the intercept-only model is `F = (n - 2) r² / (1 - r²) = t²`; the
   coefficient of determination `1 - RSS / Σ (gᵢ - ḡ)²` is `r²`; the likelihood-ratio statistic of
   the Gaussian model, `n log (Σ (gᵢ - ḡ)² / RSS)` (twice the difference of the maximized
   log-likelihoods, the error variance being maximized out), is `-n log (1 - r²)`; `t²`, `F`, `R²`
   and the LR statistic are strictly increasing functions of `|r|` on `[0, 1)`.
2. (Matrix form, Section 3.1.) If every row of the gene matrix `G` (genes × samples) and of the
   genotype matrix `S` (SNPs × samples) has zero sum and unit sum of squares, then `G Sᵀ` has the
   gene–SNP correlations as entries, and, for a threshold `0 ≤ c < 1` and a pair with `|r| < 1`, the
   pair has `|r| > c` exactly when `|t| > c √((n - 2) / (1 - c²))`.
3. (Covariates, Section 3.2.) With `Z₀` the intercept and `k` covariates (any `Z₀` with `Z₀ᵀ Z₀` and
   the extended design's Gram matrix invertible), the `t` statistic of the genotype coefficient in
   the regression on `[Z₀ | s]` is `c √((n - card p - 1) / (1 - c²))` with `c` the cosine of the
   residuals of `g` and `s` after projecting out `Z₀`; when the intercept lies in the span of the
   columns of `Z₀` this cosine is the sample correlation of the residuals, and the degrees of
   freedom `n - k - 2` account for the `k + 1` projected regressors.
4. (Correlated or heteroskedastic errors, Section 3.4.) If `K` is positive definite and
   `ε ∼ N(0, σ² K)` (a Gaussian vector law, `σ > 0`, on a probability space), `W` with `W K Wᵀ = 1`
   (such as the inverse square root of `K`) whitens: `σ⁻¹ W ε` is a standard Gaussian vector, and
   the `t` statistic of a coefficient in the whitened regression of `W y` on `W Z`
   has Student's `t` law on `n - p` degrees of freedom; `K` has a symmetric inverse square root
   `W` (`W K Wᵀ = 1`, `W W = K⁻¹`). By item 3 for the design `[W Z₀ | W s]` this `t` statistic is
   the cosine statistic of the whitened residuals, which needs no centring.
5. (Genotype as a factor, Section 3.3.) For dummies `s₁, s₂`, the model `R² = (RSS₀ - RSS₁) / RSS₀`,
   with `RSS₀` the residual sum of squares of `Z₀` and `RSS₁` that of `[Z₀ | s₁ | s₂]`, equals the
   sum of the squared cosines of the `Z₀`-residual of `g` with the `Z₀`-residual of `s₁` and with
   the residual of the `Z₀`-residual of `s₂` after projecting out the `Z₀`-residual of `s₁`; the
   joint `F` statistic (`nestedFStatistic`) is `((n - card p - 2) / 2) R² / (1 - R²)` and the
   likelihood-ratio statistic `n log (RSS₀ / RSS₁)` is `-n log (1 - R²)`, strictly increasing
   functions of `R²`.

Source: Shabalin (2012), Sections 3.1–3.4, <https://doi.org/10.1093/bioinformatics/bts163>
(Section 3.1: the correlation form; Section 3.2: covariates, the Frisch–Waugh–Lovell theorem;
Section 3.3: genotype as a factor; Section 3.4: generalized least squares by whitening). -/
theorem_wanted snp_regression_correlation_form :
    (∀ (n : ℕ) (g s : Fin n → ℝ), 3 ≤ n → IsUnit ((designMatrix s)ᵀ * designMatrix s) →
      0 < ∑ i, (g i - (∑ j, g j) / n) ^ 2 → |sampleCorrelation g s| < 1 →
      coefficientTStatistic (designMatrix s) 1 0 g =
          sampleCorrelation g s * Real.sqrt (((n : ℝ) - 2) / (1 - sampleCorrelation g s ^ 2)) ∧
        nestedFStatistic (designMatrix s) (Matrix.of fun _ (_ : Unit) => (1 : ℝ)) g =
          ((n : ℝ) - 2) * sampleCorrelation g s ^ 2 / (1 - sampleCorrelation g s ^ 2) ∧
        1 - rssDesign (designMatrix s) g / ∑ i, (g i - (∑ j, g j) / n) ^ 2 =
          sampleCorrelation g s ^ 2 ∧
        (n : ℝ) * Real.log ((∑ i, (g i - (∑ j, g j) / n) ^ 2) / rssDesign (designMatrix s) g) =
          -(n : ℝ) * Real.log (1 - sampleCorrelation g s ^ 2)) ∧
    (∀ n : ℕ, 3 ≤ n →
      StrictMonoOn (fun r : ℝ => (r * Real.sqrt (((n : ℝ) - 2) / (1 - r ^ 2))) ^ 2)
        (Set.Ico 0 1) ∧
      StrictMonoOn (fun r : ℝ => ((n : ℝ) - 2) * r ^ 2 / (1 - r ^ 2)) (Set.Ico 0 1) ∧
      StrictMonoOn (fun r : ℝ => r ^ 2) (Set.Ico 0 1) ∧
      StrictMonoOn (fun r : ℝ => -(n : ℝ) * Real.log (1 - r ^ 2)) (Set.Ico 0 1)) ∧
    (∀ (n p q : ℕ) (G : Matrix (Fin p) (Fin n) ℝ) (S : Matrix (Fin q) (Fin n) ℝ),
      3 ≤ n → (∀ i, ∑ j, G i j = 0 ∧ ∑ j, G i j ^ 2 = 1) →
      (∀ i, ∑ j, S i j = 0 ∧ ∑ j, S i j ^ 2 = 1) →
      (∀ i j, (G * Sᵀ) i j = sampleCorrelation (G i) (S j)) ∧
      (∀ c : ℝ, 0 ≤ c → c < 1 → ∀ i j, |(G * Sᵀ) i j| < 1 →
        (c < |(G * Sᵀ) i j| ↔
          c * Real.sqrt (((n : ℝ) - 2) / (1 - c ^ 2)) <
            |coefficientTStatistic (designMatrix (S j)) 1 0 (G i)|))) ∧
    (∀ (n : ℕ) (p : Type*) [Fintype p] [DecidableEq p] (Z₀ : Matrix (Fin n) p ℝ)
        (g s : Fin n → ℝ),
      IsUnit (Z₀ᵀ * Z₀) →
      IsUnit ((Matrix.fromCols Z₀ (Matrix.of fun i (_ : Unit) => s i))ᵀ *
        Matrix.fromCols Z₀ (Matrix.of fun i (_ : Unit) => s i)) →
      Fintype.card p + 1 < n →
      coefficientTStatistic (Matrix.fromCols Z₀ (Matrix.of fun i (_ : Unit) => s i))
          (Sum.inr ()) 0 g =
          cosine (residualMatrix Z₀ *ᵥ g) (residualMatrix Z₀ *ᵥ s) *
            Real.sqrt (((n : ℝ) - (Fintype.card p + 1)) /
              (1 - cosine (residualMatrix Z₀ *ᵥ g) (residualMatrix Z₀ *ᵥ s) ^ 2)) ∧
        ((∃ c : p → ℝ, Z₀ *ᵥ c = fun _ => 1) →
          cosine (residualMatrix Z₀ *ᵥ g) (residualMatrix Z₀ *ᵥ s) =
            sampleCorrelation (residualMatrix Z₀ *ᵥ g) (residualMatrix Z₀ *ᵥ s))) ∧
    (∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), K.PosDef →
      ∃ W : Matrix (Fin n) (Fin n) ℝ, Wᵀ = W ∧ W * K * Wᵀ = 1 ∧ W * W = K⁻¹) ∧
    (∀ (n : ℕ) (p : Type*) [Fintype p] [DecidableEq p] (K W : Matrix (Fin n) (Fin n) ℝ)
        (Z : Matrix (Fin n) p ℝ) (β : p → ℝ) {Ω : Type*} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (ε : Ω → Fin n → ℝ) (σ : ℝ),
      K.PosDef → W * K * Wᵀ = 1 → 0 < σ →
      HasLaw (fun ω => (WithLp.toLp 2 (ε ω) : EuclideanSpace ℝ (Fin n)))
        (multivariateGaussian 0 (σ ^ 2 • K)) μ →
      HasLaw (fun ω => σ⁻¹ • (W *ᵥ ε ω)) (Measure.pi fun _ : Fin n => gaussianReal 0 1) μ ∧
      (IsUnit ((W * Z)ᵀ * (W * Z)) → Fintype.card p < n → ∀ j : p,
        HasLaw (fun ω => coefficientTStatistic (W * Z) j β (W *ᵥ (Z *ᵥ β + ε ω)))
          (studentTMeasure (n - Fintype.card p)) μ)) ∧
    (∀ (n q : ℕ), q + 2 < n →
      StrictMonoOn (fun R : ℝ => (((n : ℝ) - (q + 2)) / 2) * (R / (1 - R))) (Set.Ico 0 1) ∧
      StrictMonoOn (fun R : ℝ => -(n : ℝ) * Real.log (1 - R)) (Set.Ico 0 1)) ∧
    (∀ (n : ℕ) (p : Type*) [Fintype p] [DecidableEq p] (Z₀ : Matrix (Fin n) p ℝ)
        (g s₁ s₂ : Fin n → ℝ), IsUnit (Z₀ᵀ * Z₀) →
      IsUnit ((Matrix.fromCols Z₀ (Matrix.of fun i (j : Fin 2) => ![s₁ i, s₂ i] j))ᵀ *
        Matrix.fromCols Z₀ (Matrix.of fun i (j : Fin 2) => ![s₁ i, s₂ i] j)) →
      Fintype.card p + 2 < n → 0 < rssDesign Z₀ g →
      (rssDesign Z₀ g -
          rssDesign (Matrix.fromCols Z₀ (Matrix.of fun i (j : Fin 2) => ![s₁ i, s₂ i] j)) g) /
            rssDesign Z₀ g =
          cosine (residualMatrix Z₀ *ᵥ g) (residualMatrix Z₀ *ᵥ s₁) ^ 2 +
            cosine (residualMatrix Z₀ *ᵥ g) (residualMatrix
              (Matrix.of fun i (_ : Unit) => (residualMatrix Z₀ *ᵥ s₁) i) *ᵥ
                (residualMatrix Z₀ *ᵥ s₂)) ^ 2 ∧
        nestedFStatistic (Matrix.fromCols Z₀ (Matrix.of fun i (j : Fin 2) => ![s₁ i, s₂ i] j))
            Z₀ g =
          (((n : ℝ) - (Fintype.card p + 2)) / 2) *
            (((rssDesign Z₀ g -
                rssDesign (Matrix.fromCols Z₀ (Matrix.of fun i (j : Fin 2) => ![s₁ i, s₂ i] j))
                  g) / rssDesign Z₀ g) /
              (1 - (rssDesign Z₀ g -
                rssDesign (Matrix.fromCols Z₀ (Matrix.of fun i (j : Fin 2) => ![s₁ i, s₂ i] j))
                  g) / rssDesign Z₀ g)) ∧
        (n : ℝ) * Real.log (rssDesign Z₀ g /
            rssDesign (Matrix.fromCols Z₀ (Matrix.of fun i (j : Fin 2) => ![s₁ i, s₂ i] j)) g) =
          -(n : ℝ) * Real.log (1 - (rssDesign Z₀ g -
            rssDesign (Matrix.fromCols Z₀ (Matrix.of fun i (j : Fin 2) => ![s₁ i, s₂ i] j)) g) /
              rssDesign Z₀ g))

end WantedExt.Biology.SNPRegressionCorrelationFormWanted
