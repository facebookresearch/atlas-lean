/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.StratifiedLDScore

/-!
# SumHer: expected association statistics and plug-in heritability estimates
-/

@[expose] public section

namespace WantedExt.Biology.SumHerWanted

open MeasureTheory
open MathlibExt.Biology.StatisticalGenetics

/-- Annotation-based expected per-SNP heritability of SNP `j`: `∑ k, a j k * τ k`, for
annotations `a j k` and parameters `τ k`. At fitted parameters `τhat`, this is the plug-in
estimate `e_j` reported by SumHer. -/
noncomputable def perSnpHeritability {m K : ℕ} (a : Fin m → Fin K → ℝ)
    (τ : Fin K → ℝ) (j : Fin m) : ℝ :=
  ∑ k, a j k * τ k

/-- SumHer's baseline-one expected-statistic predictor of SNP `j`:
`1 + n * ∑ l ∈ W j, (LDScore.ldCorr C j l) ^ 2 * perSnpHeritability a τ l`, using the
reference-panel correlations `LDScore.ldCorr C j l` and a prescribed neighborhood `W j` of
each SNP. -/
noncomputable def associationPredictor {q m K : ℕ} (n : ℕ)
    (C : Matrix (Fin q) (Fin m) ℝ) (W : Fin m → Finset (Fin m))
    (a : Fin m → Fin K → ℝ) (τ : Fin K → ℝ) (j : Fin m) : ℝ :=
  1 + n * ∑ l ∈ W j, LDScore.ldCorr C j l ^ 2 * perSnpHeritability a τ l

/-- Total SNP heritability obtained by summing SumHer's per-SNP plug-in estimates. -/
noncomputable def totalHeritability {m K : ℕ} (a : Fin m → Fin K → ℝ)
    (τhat : Fin K → ℝ) : ℝ :=
  ∑ j, perSnpHeritability a τhat j

/-- **SumHer's annotation model and expected association statistics.** In the standardized
random-effects model, the variance contributed by SNP `j` is `∑ k, a j k * τ k`.
The second conjunct gives the expectation of the linear-score proxy
`D.chiSq X j = n * (D.betaHat X j)^2`, with residual intercept `sigmaE2`.
The source instead defines `S_j = n * r_j^2 / (1 - r_j^2)`, where
`r_j = X_jᵀ Y / n` is the sample correlation with the separately standardized phenotype `Y`.
For small `r_j^2`, this statistic is approximated by `n * r_j^2`. The proxy uses
`D.betaHat X j = X_jᵀ y / n` for `y = D.pheno X`, which is not standardized in each
realization; identifying it with `r_j` also requires a phenotype-standardization approximation.
These source-to-proxy replacements form an additional approximation step whose error is not
bounded here.

Replacing the proxy's residual intercept by `1`, replacing study LD by reference-panel LD,
and retaining only SNPs in `W j` gives SumHer's approximate predictor. Here `hbaseline`,
`hreference`, and `htail` explicitly bound these three errors; the source supplies no universal
numerical tolerance. The third conjunct bounds only the proxy-to-predictor expectation error
by `baselineError + n * (referenceError j + tailError j)`, not the gap from `E[S_j]`.

The probability measure, centered square-integrable effects and noise, diagonal second moments
and effect-noise orthogonality give the source's variance interpretation. The latter moment
conditions are supplied by `D` and suffice in place of independence. `hresidual` normalizes the
phenotype's average variance to one, not its sample variance in each realization. `X` and `C`
are fixed standardized study and reference matrices; `W` is a prescribed finite neighborhood,
such as a one-centimorgan window.

The predictor minus its intercept is linear in `τ`, with annotation-weighted reference LD
scores. `τhat` denotes a supplied regression fit; its plug-in per-SNP estimates and total are
`perSnpHeritability a τhat` and `totalHeritability a τhat`. No particular regression loss or
statistical consistency guarantee is specified by this statement.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, "Improved genetic prediction of complex
traits from individual-level data or summary statistics", Nature Communications 12 (2021),
4192, Methods, "Heritability models", equations (2) and (3),
https://doi.org/10.1038/s41467-021-24485-y. -/
public theorem_wanted expected_association_statistics
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n q m K : ℕ} (hn : n ≠ 0) (hq : q ≠ 0) (hm : 0 < m) (hK : 0 < K)
    (D : StratifiedLDScore.Model μ n m)
    (X : Matrix (Fin n) (Fin m) ℝ) (hX : LDScore.IsStandardized X)
    (C : Matrix (Fin q) (Fin m) ℝ) (hC : LDScore.IsStandardized C)
    (W : Fin m → Finset (Fin m)) (a : Fin m → Fin K → ℝ)
    (τ τhat : Fin K → ℝ)
    (hvariance : ∀ j, D.sigma2 j = perSnpHeritability a τ j)
    (hbeta : ∀ j, ∫ ω, D.beta j ω ∂μ = 0)
    (hnoise : ∀ i, ∫ ω, D.eps i ω ∂μ = 0)
    (hresidual : D.sigmaE2 = 1 - ∑ j, D.sigma2 j)
    (baselineError : ℝ) (referenceError tailError : Fin m → ℝ)
    (hbaseline : |D.sigmaE2 - 1| ≤ baselineError)
    (hreference : ∀ j, ∑ l ∈ W j,
      |LDScore.ldCorr X j l ^ 2 - LDScore.ldCorr C j l ^ 2| * D.sigma2 l ≤
        referenceError j)
    (htail : ∀ j, ∑ l ∈ Finset.univ \ W j,
      LDScore.ldCorr X j l ^ 2 * D.sigma2 l ≤ tailError j) :
    (∀ j, ∫ ω, D.beta j ω ^ 2 ∂μ = perSnpHeritability a τ j) ∧
    (∀ j, ∫ ω, D.chiSq X j ω ∂μ =
      D.sigmaE2 + n * ∑ l, LDScore.ldCorr X j l ^ 2 * perSnpHeritability a τ l) ∧
    (∀ j, |(∫ ω, D.chiSq X j ω ∂μ) - associationPredictor n C W a τ j| ≤
      baselineError + n * (referenceError j + tailError j)) ∧
    (∀ (t : Fin K → ℝ) (j : Fin m), associationPredictor n C W a t j =
      1 + n * ∑ k, t k * StratifiedLDScore.annotLDScore C
        (fun l k => if l ∈ W j then a l k else 0) j k) ∧
    totalHeritability a τhat = ∑ k, τhat k * ∑ j, a j k

end WantedExt.Biology.SumHerWanted
