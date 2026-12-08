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

@[expose] public section

namespace WantedExt.Biology.CrossTraitLaplacianWanted

open Matrix MeasureTheory ProbabilityTheory Filter
open Cslib.MachineLearning.LeastSquares
open MathlibExt.Probability.Statistics.GaussianGraphicalModel
open scoped BigOperators Topology NNReal

/-- Data for `K` individual-level traits and `M` summary-only traits, all sharing `P` SNPs:
for each individual-level trait `k`, a positive sample size `n k`, an `n k × P` genotype
matrix `design k`, responses `response k` and a fixed intercept `intercept k`; fixed
summary effects `summary m j`; SNP-specific weights `individualWeight j k k'` between
individual-level traits, of which only the entries with `k < k'` are used, and
`summaryWeight k m j` between individual-level trait `k` and summary trait `m`. The index
`primary` marks the primary trait and forces `K > 0`. -/
structure Data (K P M : ℕ) where
  primary : Fin K
  n : Fin K → ℕ
  sampleSize_pos : ∀ k, 0 < n k
  design : (k : Fin K) → Matrix (Fin (n k)) (Fin P) ℝ
  response : (k : Fin K) → Fin (n k) → ℝ
  intercept : Fin K → ℝ
  summary : Fin M → Fin P → ℝ
  individualWeight : Fin P → Matrix (Fin K) (Fin K) ℝ
  summaryWeight : Fin K → Fin M → Fin P → ℝ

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

/-- The two sparsity choices: the Lasso, and the minimax concave penalty (MCP) with a real
shape parameter `γ`; this type does not constrain `γ` (the intended domain is `γ > 0`). -/
inductive Sparsity where
  | lasso
  | mcp (γ : ℝ)

/-- One coefficient's sparsity penalty with tuning parameter `lam1`: the Lasso penalty `lam1 *
|t|`, or the MCP with shape parameter `γ`, `lam1 * ∫ x in 0..|t|, max (1 - x / (γ * lam1))
0`. At `lam1 = 0` the MCP is zero; in its integrand Lean's convention `x / 0 = 0` applies. -/
noncomputable def coefficientPenalty (p : Sparsity) (lam1 t : ℝ) : ℝ :=
  match p with
  | .lasso => lam1 * |t|
  | .mcp γ => lam1 * ∫ x in (0 : ℝ)..|t|, max (1 - x / (γ * lam1)) 0

/-- The normalized penalized regression objective of trait `k`, with its intercept held fixed:
the residual sum of squares of `response k - intercept k` against `design k`, divided by
`2 n_k`, plus the sparsity penalty `∑ j, coefficientPenalty p lam1 (β j)` (for the Lasso,
`lam1 * ∑ j, |β j|`). -/
noncomputable def traitObjective {K P M : ℕ} (d : Data K P M) (p : Sparsity)
    (lam1 : ℝ) (k : Fin K) (β : Fin P → ℝ) : ℝ :=
  match p with
  | .lasso =>
      lasso (d.design k) (fun i => d.response k i - d.intercept k)
        (2 * (d.n k : ℝ) * lam1) β / (2 * (d.n k : ℝ))
  | .mcp γ =>
      rss (d.design k) (fun i => d.response k i - d.intercept k) β /
        (2 * (d.n k : ℝ)) + ∑ j, coefficientPenalty (.mcp γ) lam1 (β j)

/-- Cross-trait penalty `lam2 / 2 * (∑ k < k', ∑ j, a j k k' * (β k j - β k' j) ^ 2 + ∑ k, ∑
m, ∑ j, b k m j * (β k j - s m j) ^ 2)`, where `a = d.individualWeight`, `b =
d.summaryWeight` and `s = d.summary`. Each unordered distinct individual-trait pair occurs
once (`k < k'`); summary effects are fixed and may be absent (`M = 0`). -/
noncomputable def crossTraitPenalty {K P M : ℕ} (d : Data K P M) (lam2 : ℝ)
    (β : Fin K → Fin P → ℝ) : ℝ :=
  lam2 / 2 *
    ((∑ k, ∑ k' ∈ Finset.univ.filter (fun k' => k < k'),
        ∑ j, d.individualWeight j k k' * (β k j - β k' j) ^ 2) +
      ∑ k, ∑ m, ∑ j, d.summaryWeight k m j * (β k j - d.summary m j) ^ 2)

/-- The cross-trait penalized least-squares objective: the sum over the individual-level
traits `k` of `traitObjective d p lam1 k (β k)` (the residual sum of squares divided by `2
n_k` plus the sparsity penalty of trait `k`'s coefficients), plus the cross-trait penalty
`crossTraitPenalty d lam2 β`. -/
noncomputable def objective {K P M : ℕ} (d : Data K P M) (p : Sparsity)
    (lam1 lam2 : ℝ) (β : Fin K → Fin P → ℝ) : ℝ :=
  (∑ k, traitObjective d p lam1 k (β k)) + crossTraitPenalty d lam2 β

/-- All cross-trait estimates: the argmin set, without an existence or uniqueness
assertion. Intercepts, summary effects, and adjacency weights remain fixed. -/
noncomputable def estimates {K P M : ℕ} (d : Data K P M) (p : Sparsity)
    (lam1 lam2 : ℝ) : Set (Fin K → Fin P → ℝ) :=
  {β | IsMinOn (objective d p lam1 lam2) Set.univ β}

/-- The symmetric weight matrix at SNP `j` on the `K` individual-level and `M` summary traits:
the entry between distinct individual-level traits `k < k'` (in either order) is
`d.individualWeight j k k'`, the entry between individual-level trait `k` and summary
trait `m` (in either order) is `d.summaryWeight k m j`, and the diagonal and
summary-to-summary entries are zero. -/
noncomputable def graphWeights {K P M : ℕ} (d : Data K P M) (j : Fin P) :
    Matrix (Fin K ⊕ Fin M) (Fin K ⊕ Fin M) ℝ :=
  fun u v => match u, v with
  | .inl k, .inl k' =>
      if k < k' then d.individualWeight j k k'
      else if k' < k then d.individualWeight j k' k else 0
  | .inl k, .inr m => d.summaryWeight k m j
  | .inr m, .inl k => d.summaryWeight k m j
  | .inr _, .inr _ => 0

/-- The augmented effect vector at SNP `j`, indexed by the `K` individual-level and `M`
summary traits: its coordinate at individual-level trait `k` is `β k j`, and its
coordinate at summary trait `m` is the fixed summary effect `d.summary m j`. -/
def augmentedEffect {K P M : ℕ} (d : Data K P M)
    (β : Fin K → Fin P → ℝ) (j : Fin P) : Fin K ⊕ Fin M → ℝ :=
  Sum.elim (fun k => β k j) (fun m => d.summary m j)

/-- The weighted Laplacian energy `zᵀ (diag(W 1) - W) z`. -/
noncomputable def laplacianEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ :=
  z ⬝ᵥ (diagonal (fun i => ∑ j, W i j) - W) *ᵥ z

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

/-- **Cross-trait Laplacian-penalized least squares.** The argmin set is exactly
that of normalized residual sums of squares plus Lasso or MCP sparsity and the
cross-trait penalty. At `lam2 = 0` its minimizers are exactly the tuples of
independent per-trait penalized-regression minimizers. For every fixed effect
array, MCP converges to Lasso as the real shape parameter tends to `+∞`.
With nonnegative weights and tuning parameters, the Lasso objective is convex.
The cross-trait penalty equals `lam2/2` times the summed augmented Laplacian
energies, counting each unordered edge once.

Sample sizes are positive and `primary` guarantees a nonempty trait collection;
`M = 0` and `lam1 = 0` are allowed. MCP uses `γ > 0`; its zero-weight extension is
identically zero. The limit is pointwise in effects, in the usual real topology.
No condition `P > n_k`, minimizer existence, strict convexity, or uniqueness is
asserted. The sampling model is `IsGaussianModel`; the conclusions are
deterministic and therefore require no noise-law hypotheses after observation.

Source: W. Chung et al., "Efficient cross-trait penalized regression increases
prediction accuracy in large cohorts using secondary phenotypes", Nature
Communications 10 (2019), Methods, "Prediction model", "Sparsity penalty", and
"Cross-trait penalty", equations (1)–(3),
https://doi.org/10.1038/s41467-019-08535-0. -/
public theorem_wanted crossTrait_penalized_leastSquares {K P M : ℕ}
    (d : Data K P M)
    (ha : ∀ j k k', k < k' → 0 ≤ d.individualWeight j k k')
    (hb : ∀ k m j, 0 ≤ d.summaryWeight k m j)
    (p : Sparsity) (hγ : ∀ γ, p = .mcp γ → 0 < γ)
    (lam1 lam2 : ℝ) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) :
    (let F := fun β : Fin K → Fin P → ℝ =>
      (∑ k, (∑ i, (d.response k i - d.intercept k -
          ∑ j, d.design k i j * β k j) ^ 2) / (2 * (d.n k : ℝ))) +
        (∑ k, ∑ j, coefficientPenalty p lam1 (β k j)) +
        crossTraitPenalty d lam2 β
     ∀ βhat, βhat ∈ estimates d p lam1 lam2 ↔ IsMinOn F Set.univ βhat) ∧
    (∀ βhat, βhat ∈ estimates d p lam1 0 ↔
      ∀ k, IsMinOn (traitObjective d p lam1 k) Set.univ (βhat k)) ∧
    (∀ β : Fin K → Fin P → ℝ,
      Tendsto (fun γ : ℝ => ∑ k, ∑ j, coefficientPenalty (.mcp γ) lam1 (β k j))
        atTop (𝓝 (lam1 * ∑ k, ∑ j, |β k j|))) ∧
    ConvexOn ℝ Set.univ (objective d .lasso lam1 lam2) ∧
    (∀ β, crossTraitPenalty d lam2 β =
      lam2 / 2 * ∑ j, laplacianEnergy (graphWeights d j) (augmentedEffect d β j))

end WantedExt.Biology.CrossTraitLaplacianWanted
