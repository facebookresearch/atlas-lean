/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Regression.LeastSquares
public import MathlibExt.Probability.Statistics.GaussianGraphicalModel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr
public import Domains.Biology.StatisticalGenetics.CrossTraitLaplacian
public import Domains.Biology.StatisticalGenetics.LDScore

@[expose] public section

namespace WantedExt.Biology.CrossTraitLaplacianWanted

open Matrix MeasureTheory ProbabilityTheory Filter
open Cslib.MachineLearning.LeastSquares
open MathlibExt.Probability.Statistics.GaussianGraphicalModel
open MathlibExt.Biology.StatisticalGenetics
open scoped BigOperators Topology NNReal

/-- The Gaussian sampling model before observing responses: for every trait `k` and individual
`i`, almost surely `Y k i = d.intercept k + ∑ j, d.design k i j * trueEffect k j + ε k i`,
where each error `ε k i` is measurable with law `N(0, σ_k²)` and, within each trait, the
errors are mutually independent. No independence between traits is imposed. -/
def IsGaussianModel {K P M : ℕ} (d : Data K P M) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y ε : (k : Fin K) → Fin (d.n k) → Ω → ℝ)
    (trueEffect : Fin K → Fin P → ℝ) (σ : Fin K → ℝ≥0) : Prop :=
  (∀ k i, Measurable (ε k i) ∧ μ.map (ε k i) = gaussianReal 0 (σ k ^ 2)) ∧
  (∀ k, iIndepFun (ε k) μ) ∧
  ∀ k i, ∀ᵐ ω ∂μ,
    Y k i ω = d.intercept k + (∑ j, d.design k i j * trueEffect k j) + ε k i ω

/-- For a symmetric real matrix `W` (`Wᵀ = W`) and every vector `z`, the weighted Laplacian
energy `zᵀ (diag(W 1) - W) z` equals `(∑ i, ∑ j, W i j * (z i - z j) ^ 2) / 2`. -/
theorem laplacianEnergy_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (hW : Wᵀ = W) (z : ι → ℝ) :
    laplacianEnergy W z = (∑ i, ∑ j, W i j * (z i - z j) ^ 2) / 2 :=
  (dotProduct_laplacian_mulVec_and_posDef_leroux hW).1 z

/-- Convexity on all of `ℝ^P` of the normalized single-trait Lasso objective `traitObjective d
.lasso lam1 k` (the trait's residual sum of squares divided by `2 n_k`, plus `lam1` times
the sum of absolute coefficients), for `lam1 ≥ 0`. -/
theorem convexOn_traitLasso {K P M : ℕ} (d : Data K P M) (lam1 : ℝ)
    (hlam1 : 0 ≤ lam1) (k : Fin K) :
    ConvexOn ℝ Set.univ (traitObjective d .lasso lam1 k) := by
  change ConvexOn ℝ Set.univ (fun β =>
    lasso (d.design k) (fun i => d.response k i - d.intercept k)
      (2 * (d.n k : ℝ) * lam1) β / (2 * (d.n k : ℝ)))
  have hn : 0 < (d.n k : ℝ) := by exact_mod_cast d.sampleSize_pos k
  have h := convexOn_lasso (d.design k)
    (fun i => d.response k i - d.intercept k)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn.le) hlam1)
  simpa [div_eq_mul_inv, mul_comm] using
    h.smul (inv_nonneg.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn.le))

/-- **Coordinate-descent update for cross-trait penalized regression.** Let every genotype
matrix be standardized (`IsStandardized`: for every trait $k$ and SNP $j$,
$\sum_i x_{kij} = 0$ and $\sum_i x_{kij}^2 = n_k$), let the responses be centered
($\sum_i y_{ki} = 0$), and let the weights and the tuning parameters $\lambda_1, \lambda_2$ be
nonnegative, as in `crossTrait_penalized_leastSquares`. Fix current coefficients
$\tilde\beta$ (`βt`), a trait $k'$ and a SNP $j'$, and let `restricted p b` be the objective
`objective d p lam1 lam2` with $\beta_{k'j'}$ replaced by $b$ and all other coefficients at
$\tilde\beta$. Write $a_{kk'j'}$ for the weight `graphWeights d j' (.inl k) (.inl k')` of the
distinct traits $k$ and $k'$, $a_{k'(K+m)j'}$ for `d.summaryWeight k' m j'` and
$\hat s_{mj'}$ for `d.summary m j'`. Define the partial residuals
$\tilde r_i = y_{k'i} - \sum_{j \ne j'} x_{k'ij}\tilde\beta_{k'j}$ (`r`) and the summaries
$\tilde\zeta = \frac{1}{n_{k'}}\sum_i x_{k'ij'}\tilde r_i$ (`ζ`); $\tilde\xi$ (`ξ`), which is
$\lambda_2$ times $\sum_{k \ne k'} a_{kk'j'}\tilde\beta_{kj'} + \sum_m a_{k'(K+m)j'}\hat s_{mj'}$;
$d_{k'j'} = \sum_{k \ne k'} a_{kk'j'} + \sum_m a_{k'(K+m)j'}$ (`deg`); and
$\tilde b = \tilde\zeta + \tilde\xi$ (`bt`). Then:

1. for the Lasso and for the MCP, `restricted p b` equals
   $\frac12(b - \tilde b)^2 + p^{\mathrm{sp}}(b) + \frac{\lambda_2}{2} d_{k'j'} b^2$ plus a
   constant independent of $b$, where $p^{\mathrm{sp}}(b)$ is `coefficientPenalty p lam1 b`;
2. for the Lasso, a real $b$ minimizes `restricted .lasso` if and only if
   $b = \operatorname{sgn}(\tilde b)(|\tilde b| - \lambda_1)_+ / (1 + \lambda_2 d_{k'j'})$
   (`lassoUpdate`, written with `softThreshold`);
3. for the MCP with $\gamma(1 + \lambda_2 d_{k'j'}) > 1$, a real $b$ minimizes
   `restricted (.mcp γ)` if and only if $b$ equals `mcpUpdate γ`, namely
   $\gamma\operatorname{sgn}(\tilde b)(|\tilde b| - \lambda_1)_+$ divided by
   $\gamma(1 + \lambda_2 d_{k'j'}) - 1$ when
   $|\tilde b| \le \gamma\lambda_1(1 + \lambda_2 d_{k'j'})$,
   and $\tilde b / (1 + \lambda_2 d_{k'j'})$ otherwise;
4. `mcpUpdate γ` tends to `lassoUpdate` as $\gamma \to \infty$.

The centering `_hy` of the responses is part of the source's standardization, but the statement
does not need it: the intercepts are the fixed `d.intercept k`, and with centered genotype
columns they only change the constant in 1.

Source: W. Chung, J. Chen, C. Turman, S. Lindstrom, Z. Zhu, P.-R. Loh, P. Kraft and L. Liang,
"Efficient cross-trait penalized regression increases prediction accuracy in large cohorts
using secondary phenotypes", Nature Communications 10 (2019), Methods, "Coordinate descent
algorithm": the standardization, the univariate problem, Eqs. (4)–(5) and the limit stated after
Eq. (5), https://doi.org/10.1038/s41467-019-08535-0, PMCID PMC6361917. For `M > 0` the source
displays the summary terms of $\tilde\xi$ and $d_{k'j'}$ differently; it does not prove them in
the form used here. -/
public theorem_wanted coordinateDescent_update {K P M : ℕ} (d : Data K P M)
    (ha : ∀ j k k', k < k' → 0 ≤ d.individualWeight j k k')
    (hb : ∀ k m j, 0 ≤ d.summaryWeight k m j)
    (hX : ∀ k, LDScore.IsStandardized (d.design k))
    (_hy : ∀ k, ∑ i, d.response k i = 0)
    (lam1 lam2 : ℝ) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (βt : Fin K → Fin P → ℝ) (k' : Fin K) (j' : Fin P) :
    let restricted : Sparsity → ℝ → ℝ := fun p b =>
      objective d p lam1 lam2 (Function.update βt k' (Function.update (βt k') j' b))
    let r : Fin (d.n k') → ℝ := fun i =>
      d.response k' i - ∑ j ∈ Finset.univ.erase j', d.design k' i j * βt k' j
    let ζ : ℝ := (∑ i, d.design k' i j' * r i) / (d.n k' : ℝ)
    let ξ : ℝ := lam2 * ((∑ k ∈ Finset.univ.erase k',
        graphWeights d j' (.inl k) (.inl k') * βt k j') +
      ∑ m, d.summaryWeight k' m j' * d.summary m j')
    let deg : ℝ := (∑ k ∈ Finset.univ.erase k', graphWeights d j' (.inl k) (.inl k')) +
      ∑ m, d.summaryWeight k' m j'
    let bt : ℝ := ζ + ξ
    let lassoUpdate : ℝ := softThreshold lam1 bt / (1 + lam2 * deg)
    let mcpUpdate : ℝ → ℝ := fun γ =>
      if |bt| ≤ γ * lam1 * (1 + lam2 * deg) then
        γ * softThreshold lam1 bt / (γ * (1 + lam2 * deg) - 1)
      else bt / (1 + lam2 * deg)
    (∀ p, ∃ C : ℝ, ∀ b, restricted p b =
      1 / 2 * (b - bt) ^ 2 + coefficientPenalty p lam1 b + lam2 / 2 * deg * b ^ 2 + C) ∧
    (∀ b, IsMinOn (restricted .lasso) Set.univ b ↔ b = lassoUpdate) ∧
    (∀ γ, 1 < γ * (1 + lam2 * deg) →
      ∀ b, IsMinOn (restricted (.mcp γ)) Set.univ b ↔ b = mcpUpdate γ) ∧
    Tendsto mcpUpdate atTop (𝓝 lassoUpdate)

end WantedExt.Biology.CrossTraitLaplacianWanted
