/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.ZINBWaVE
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.LocalExtr

@[expose] public noncomputable section

namespace WantedExt.Biology.ZINBWaVEWanted

open MeasureTheory ProbabilityTheory Filter
open Domains.Biology.Omics.ZINBWaVE
open MathlibExt.Probability.Causality (popVar)
open scoped Matrix NNReal unitInterval Topology

/-- Euclidean coordinates of the model parameters: the product, in this order, of the shared factor
matrix W (n × K), the cell-covariate coefficients β_μ and β_π (M × J each), the gene-covariate
coefficients γ_μ and γ_π (L × n each), the loadings α_μ and α_π (K × J each) and the gene log
inverse dispersions ζ ∈ ℝ^J. -/
abbrev Coordinates (n J M L K : ℕ) :=
  Matrix (Fin n) (Fin K) ℝ ×
  Matrix (Fin M) (Fin J) ℝ × Matrix (Fin M) (Fin J) ℝ ×
  Matrix (Fin L) (Fin n) ℝ × Matrix (Fin L) (Fin n) ℝ ×
  Matrix (Fin K) (Fin J) ℝ × Matrix (Fin K) (Fin J) ℝ × (Fin J → ℝ)

/-- Read the two channels, shared factors and log dispersions from Euclidean coordinates. -/
def parameters {n J M L K : ℕ} (c : Coordinates n J M L K) : Parameters n J M L K :=
  let (W, bm, bp, gm, gp, am, ap, z) := c
  ⟨W, ⟨bm, gm, am⟩, ⟨bp, gp, ap⟩, z⟩

/-- Balanced regularization weights with scale ε ≥ 0 for n cells and J genes: ε/J for the
cell-covariate coefficients β, ε/n for the gene-covariate coefficients γ, ε/n for the shared factor
matrix W, ε/J for the loadings α, and ε for the variance of the gene log inverse dispersions ζ. -/
def balancedWeights (n J : ℕ) (ε : ℝ≥0) : Weights :=
  ⟨ε / J, ε / n, ε / n, ε / J, ε⟩

/-- The two loading blocks concatenated along the gene index. -/
def loadings {n J M L K : ℕ} (P : Parameters n J M L K) :
    Matrix (Fin K) (Bool × Fin J) ℝ :=
  fun k cj => if cj.1 then P.zi.alpha k cj.2 else P.nb.alpha k cj.2

/-- Weighted SVD re-splitting of the shared product with both loading blocks. Zero singular
directions are padded with zero columns; positive singular directions have unit left and right
vectors. Positive factor weights give the reciprocal fourth-root scalings of Lemma 1. -/
def SVDResplit {n J M L K : ℕ} (w : Weights) (P Q : Parameters n J M L K) : Prop :=
  Q.nb.beta = P.nb.beta ∧ Q.zi.beta = P.zi.beta ∧
  Q.nb.gamma = P.nb.gamma ∧ Q.zi.gamma = P.zi.gamma ∧ Q.zeta = P.zeta ∧
  ∃ (U : Matrix (Fin n) (Fin K) ℝ)
    (V : Matrix (Bool × Fin J) (Fin K) ℝ) (s : Fin K → ℝ),
    (∀ k, 0 ≤ s k) ∧ Antitone s ∧
    Uᵀ * U = Matrix.diagonal (fun k => if 0 < s k then 1 else 0) ∧
    Vᵀ * V = Matrix.diagonal (fun k => if 0 < s k then 1 else 0) ∧
    P.W * loadings P = U * Matrix.diagonal s * Vᵀ ∧
    Q.W = ((w.alpha : ℝ) / (w.W : ℝ)) ^ (1 / 4 : ℝ) •
      (U * Matrix.diagonal (fun k => Real.sqrt (s k))) ∧
    loadings Q = ((w.W : ℝ) / (w.alpha : ℝ)) ^ (1 / 4 : ℝ) •
      (Matrix.diagonal (fun k => Real.sqrt (s k)) * Vᵀ)

/-- Local penalized-likelihood estimates with orthogonal shared-factor and joint-loading columns,
expressed in the ordinary finite-dimensional topology. Existence is not asserted for every array. -/
def localEstimates {n J M L K : ℕ} (D : Design n J M L) (w : Weights)
    (y : Fin n × Fin J → ℕ) : Set (Coordinates n J M L K) :=
  {c | IsLocalMax (fun q => (parameters q).penalizedLogLikelihood D w y) c ∧
    ∀ k l : Fin K, k ≠ l →
      (∑ i, (parameters c).W i k * (parameters c).W i l) = 0 ∧
      (∑ cj : Bool × Fin J,
        loadings (parameters c) k cj * loadings (parameters c) l cj) = 0}

/-- ZINB-WaVE regression and penalized estimation. The NB law has the stated Gamma mass,
mean and variance, and tends to Poisson as inverse dispersion grows. An independent Bernoulli
structural-zero gate gives the ZINB law. Conditional on fixed covariates, offsets and parameters,
the cell–gene counts are independent. Exponential and logistic links supply the two regressions
and gene-wise dispersions; marked constant-one columns supply unpenalized gene and cell
intercepts, whose additive surface is identifiable only up to a constant.

The objective is joint log likelihood minus the five-term Frobenius/sample-variance penalty,
with balanced weights. Sample variance requires at least two genes, and normalization requires
nonempty cells. Common shifts of log dispersions leave this penalty unchanged. Nonconcavity
is asserted as failure in general, rather than for every degenerate design. Estimation targets
local maxima; it does not guarantee a global maximum or existence for every count array.
For strictly positive factor weights, SVD re-splitting treats `α = (αμ, απ)` jointly with the
shared `W`, preserving both predictors and making the columns of `W` and the concatenated `αᵀ`
orthogonal. The reciprocal fourth-root scalings minimize the weighted factor penalty among
factorizations of the same joint product. Re-splitting therefore cannot increase the full penalty
or decrease the penalized objective.

Source: D. Risso, F. Perraudeau, S. Gribkova, S. Dudoit and J.-P. Vert,
"A general and flexible method for signal extraction from single-cell RNA-seq data",
Nature Communications 9 (2018), 284, Methods, "ZINB-WaVE model", equations (1)–(5)
(NB variance: (2); ZINB mass: (3)), and "ZINB-WaVE estimation procedure", Lemma 1,
https://doi.org/10.1038/s41467-017-02554-5, PMCID PMC5773593. -/
public theorem_wanted model_and_penalized_likelihood
    (n J M L K : ℕ) (hn : 0 < n) (hJ : 2 ≤ J)
    (D : Design n J M L) (P : Parameters n J M L K)
    (w : Weights) (ε : ℝ≥0) (y : Fin n × Fin J → ℕ) :
    (∀ (μ θ : ℝ), 0 ≤ μ → 0 < θ →
      IsProbabilityMeasure (negBinomialMeasure θ μ) ∧
      (∀ k : ℕ, (negBinomialMeasure θ μ).real {k} =
        Real.Gamma (k + θ) / (Real.Gamma (k + 1) * Real.Gamma θ) *
          (θ / (θ + μ)) ^ θ * (μ / (μ + θ)) ^ k) ∧
      (∫ k : ℕ, (k : ℝ) ∂negBinomialMeasure θ μ) = μ ∧
      variance (fun k : ℕ => (k : ℝ)) (negBinomialMeasure θ μ) = μ + μ ^ 2 / θ) ∧
    (∀ (μ : ℝ≥0) (k : ℕ), Tendsto
      (fun θ : ℝ => (negBinomialMeasure θ μ).real {k}) atTop
      (𝓝 ((poissonMeasure μ).real {k}))) ∧
    (∀ (μ θ : ℝ) (p : unitInterval), 0 ≤ μ → 0 < θ →
      IsProbabilityMeasure (zinbMeasure p θ μ) ∧
      zinbMeasure p θ μ =
        ((bernoulliMeasure true false p).prod (negBinomialMeasure θ μ)).map
          (fun z : Bool × ℕ => if z.1 then 0 else z.2) ∧
      (∀ k : ℕ, (zinbMeasure p θ μ).real {k} =
        (if k = 0 then (p : ℝ) else 0) + (1 - (p : ℝ)) *
          (negBinomialMeasure θ μ).real {k})) ∧
    IsProbabilityMeasure (P.countLaw D) ∧
    iIndepFun (fun ij : Fin n × Fin J => fun z : (Fin n × Fin J → ℕ) => z ij)
      (P.countLaw D) ∧
    (∀ ij : Fin n × Fin J,
      HasLaw (fun z : (Fin n × Fin J → ℕ) => z ij)
        (zinbMeasure (P.gate D ij.1 ij.2) (P.size ij.2) (P.mean D ij.1 ij.2))
        (P.countLaw D)) ∧
    (∀ i j, 0 < P.mean D i j ∧ 0 < P.size j ∧
      0 < (P.gate D i j : ℝ) ∧ (P.gate D i j : ℝ) < 1 ∧
      Real.log (P.mean D i j) =
        (D.X * P.nb.beta + (D.V * P.nb.gamma)ᵀ + P.W * P.nb.alpha + D.meanOffset) i j ∧
      Real.log ((P.gate D i j : ℝ) / (1 - (P.gate D i j : ℝ))) =
        (D.X * P.zi.beta + (D.V * P.zi.gamma)ᵀ + P.W * P.zi.alpha + D.gateOffset) i j ∧
      Real.log (P.size j) = P.zeta j) ∧
    (∀ (a : Fin M), D.xIntercept = some a → ∀ i j,
      D.X i a * P.nb.beta a j = P.nb.beta a j ∧
      D.X i a * P.zi.beta a j = P.zi.beta a j) ∧
    (∀ (b : Fin L), D.vIntercept = some b → ∀ i j,
      D.V j b * P.nb.gamma b i = P.nb.gamma b i ∧
      D.V j b * P.zi.gamma b i = P.zi.gamma b i) ∧
    (∀ (b b' : Fin J → ℝ) (g g' : Fin n → ℝ),
      (∀ i j, b' j + g' i = b j + g i) ↔
        ∃ c : ℝ, (∀ j, b' j = b j + c) ∧ ∀ i, g' i = g i - c) ∧
    P.logLikelihood D y =
      ∑ i, ∑ j, Real.log ((zinbMeasure (P.gate D i j) (P.size j)
        (P.mean D i j)).real {y (i, j)}) ∧
    P.penalty D w =
      (w.beta : ℝ) / 2 * (rowsSq P.nb.beta D.xIntercept + rowsSq P.zi.beta D.xIntercept) +
      (w.gamma : ℝ) / 2 * (rowsSq P.nb.gamma D.vIntercept + rowsSq P.zi.gamma D.vIntercept) +
      (w.W : ℝ) / 2 * rowsSq P.W none +
      (w.alpha : ℝ) / 2 * (rowsSq P.nb.alpha none + rowsSq P.zi.alpha none) +
      (w.zeta : ℝ) / 2 *
        ((∑ j, (P.zeta j - (∑ t, P.zeta t) / J) ^ 2) / ((J : ℝ) - 1)) ∧
    (∀ c : ℝ, ({P with zeta := fun j => P.zeta j + c} : Parameters n J M L K).penalty D w =
      P.penalty D w) ∧
    (∀ c : ℝ, popVar (fun _ : Fin J => c) = 0) ∧
    ((balancedWeights n J ε).beta : ℝ) = (ε : ℝ) / J ∧
    ((balancedWeights n J ε).alpha : ℝ) = (ε : ℝ) / J ∧
    ((balancedWeights n J ε).gamma : ℝ) = (ε : ℝ) / n ∧
    ((balancedWeights n J ε).W : ℝ) = (ε : ℝ) / n ∧
    (balancedWeights n J ε).zeta = ε ∧
    P.penalizedLogLikelihood D w y = P.logLikelihood D y - P.penalty D w ∧
    (∀ c : Coordinates n J M L K, c ∈ localEstimates D w y ↔
      (∃ S ∈ 𝓝 c, ∀ q ∈ S,
        (parameters q).penalizedLogLikelihood D w y ≤
          (parameters c).penalizedLogLikelihood D w y) ∧
      ∀ k l : Fin K, k ≠ l →
        (∑ i, (parameters c).W i k * (parameters c).W i l) = 0 ∧
        (∑ cj : Bool × Fin J,
          loadings (parameters c) k cj * loadings (parameters c) l cj) = 0) ∧
    (∃ (D₀ : Design 1 2 1 1) (y₀ : Fin 1 × Fin 2 → ℕ) (ε₀ : ℝ≥0),
      0 < ε₀ ∧ ¬ ConcaveOn ℝ Set.univ
        (fun c : Coordinates 1 2 1 1 1 =>
          (parameters c).penalizedLogLikelihood D₀ (balancedWeights 1 2 ε₀) y₀)) ∧
    (0 < w.W → 0 < w.alpha →
      ∃ Q : Parameters n J M L K, SVDResplit w P Q ∧
        Q.W * Q.nb.alpha = P.W * P.nb.alpha ∧
        Q.W * Q.zi.alpha = P.W * P.zi.alpha ∧
        (∀ k l : Fin K, k ≠ l →
          (∑ i, Q.W i k * Q.W i l) = 0 ∧
          (∑ cj : Bool × Fin J, loadings Q k cj * loadings Q l cj) = 0) ∧
        Q.countLaw D = P.countLaw D ∧ Q.logLikelihood D y = P.logLikelihood D y ∧
        (∀ R : Parameters n J M L K,
          R.W * R.nb.alpha = P.W * P.nb.alpha →
          R.W * R.zi.alpha = P.W * P.zi.alpha →
          (w.W : ℝ) * rowsSq Q.W none +
              (w.alpha : ℝ) * (rowsSq Q.nb.alpha none + rowsSq Q.zi.alpha none) ≤
            (w.W : ℝ) * rowsSq R.W none +
              (w.alpha : ℝ) * (rowsSq R.nb.alpha none + rowsSq R.zi.alpha none)) ∧
        Q.penalty D w ≤ P.penalty D w ∧
        P.penalizedLogLikelihood D w y ≤ Q.penalizedLogLikelihood D w y)

end WantedExt.Biology.ZINBWaVEWanted
