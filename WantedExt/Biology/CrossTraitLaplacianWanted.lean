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

/-- Observed data for `K` individual-level traits and `M` fixed summary traits,
all sharing `P` SNPs. `primary` labels the page's trait 1 and forces `K > 0`.
Only the upper triangle of `individualWeight` is used. -/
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

/-- The Gaussian sampling model before observing responses: within each trait,
errors are independent with law `N(0, σ_k²)`. No independence between traits is
imposed. The optimization properties below hold for arbitrary observed responses. -/
def IsGaussianModel {K P M : ℕ} (d : Data K P M) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y ε : (k : Fin K) → Fin (d.n k) → Ω → ℝ)
    (trueEffect : Fin K → Fin P → ℝ) (σ : Fin K → ℝ≥0) : Prop :=
  (∀ k i, Measurable (ε k i) ∧ μ.map (ε k i) = gaussianReal 0 (σ k ^ 2)) ∧
  (∀ k, iIndepFun (ε k) μ) ∧
  ∀ k i, ∀ᵐ ω ∂μ,
    Y k i ω = d.intercept k + (∑ j, d.design k i j * trueEffect k j) + ε k i ω

/-- The two sparsity choices; the MCP shape parameter is positive in the
intended parameter domain. -/
inductive Sparsity where
  | lasso
  | mcp (γ : ℝ)

/-- One coefficient's sparsity penalty. At `lam1 = 0`, MCP is defined to be zero,
including through Lean's total division convention in the integrand. -/
noncomputable def coefficientPenalty (p : Sparsity) (lam1 t : ℝ) : ℝ :=
  match p with
  | .lasso => lam1 * |t|
  | .mcp γ => lam1 * ∫ x in (0 : ℝ)..|t|, max (1 - x / (γ * lam1)) 0

/-- Normalized penalized regression for one trait, with fixed intercept.
The existing unnormalized `lasso` requires parameter `2 n_k lam1`. -/
noncomputable def traitObjective {K P M : ℕ} (d : Data K P M) (p : Sparsity)
    (lam1 : ℝ) (k : Fin K) (β : Fin P → ℝ) : ℝ :=
  match p with
  | .lasso =>
      lasso (d.design k) (fun i => d.response k i - d.intercept k)
        (2 * (d.n k : ℝ) * lam1) β / (2 * (d.n k : ℝ))
  | .mcp γ =>
      rss (d.design k) (fun i => d.response k i - d.intercept k) β /
        (2 * (d.n k : ℝ)) + ∑ j, coefficientPenalty (.mcp γ) lam1 (β j)

/-- Cross-trait penalty. Each unordered distinct individual-trait pair occurs
once (`k < k'`); summary effects are fixed and may be absent (`M = 0`). -/
noncomputable def crossTraitPenalty {K P M : ℕ} (d : Data K P M) (lam2 : ℝ)
    (β : Fin K → Fin P → ℝ) : ℝ :=
  lam2 / 2 *
    ((∑ k, ∑ k' ∈ Finset.univ.filter (fun k' => k < k'),
        ∑ j, d.individualWeight j k k' * (β k j - β k' j) ^ 2) +
      ∑ k, ∑ m, ∑ j, d.summaryWeight k m j * (β k j - d.summary m j) ^ 2)

/-- The cross-trait penalized least-squares objective. -/
noncomputable def objective {K P M : ℕ} (d : Data K P M) (p : Sparsity)
    (lam1 lam2 : ℝ) (β : Fin K → Fin P → ℝ) : ℝ :=
  (∑ k, traitObjective d p lam1 k (β k)) + crossTraitPenalty d lam2 β

/-- All cross-trait estimates: the argmin set, without an existence or uniqueness
assertion. Intercepts, summary effects, and adjacency weights remain fixed. -/
noncomputable def estimates {K P M : ℕ} (d : Data K P M) (p : Sparsity)
    (lam1 lam2 : ℝ) : Set (Fin K → Fin P → ℝ) :=
  {β | IsMinOn (objective d p lam1 lam2) Set.univ β}

/-- Symmetric SNP-specific weights on individual and summary traits, with no
loops and no summary-to-summary edges. -/
noncomputable def graphWeights {K P M : ℕ} (d : Data K P M) (j : Fin P) :
    Matrix (Fin K ⊕ Fin M) (Fin K ⊕ Fin M) ℝ :=
  fun u v => match u, v with
  | .inl k, .inl k' =>
      if k < k' then d.individualWeight j k k'
      else if k' < k then d.individualWeight j k' k else 0
  | .inl k, .inr m => d.summaryWeight k m j
  | .inr m, .inl k => d.summaryWeight k m j
  | .inr _, .inr _ => 0

/-- Augmented effect vector, holding summary coordinates fixed. -/
def augmentedEffect {K P M : ℕ} (d : Data K P M)
    (β : Fin K → Fin P → ℝ) (j : Fin P) : Fin K ⊕ Fin M → ℝ :=
  Sum.elim (fun k => β k j) (fun m => d.summary m j)

/-- The weighted Laplacian energy `zᵀ (diag(W 1) - W) z`. -/
noncomputable def laplacianEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ :=
  z ⬝ᵥ (diagonal (fun i => ∑ j, W i j) - W) *ᵥ z

/-- The Laplacian identity from the existing Gaussian graphical-model result;
no Leroux precision-matrix assumptions are needed for this conjunct. -/
theorem laplacianEnergy_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (hW : Wᵀ = W) (z : ι → ℝ) :
    laplacianEnergy W z = (∑ i, ∑ j, W i j * (z i - z j) ^ 2) / 2 :=
  (dotProduct_laplacian_mulVec_and_posDef_leroux hW).1 z

/-- Convexity of a normalized single-trait Lasso objective, reusing the
existing Lasso convexity theorem with the correct rescaled parameter. -/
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
