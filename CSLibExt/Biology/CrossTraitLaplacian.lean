/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.LeastSquares
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import MathlibExt.Probability.Statistics.GaussianGraphicalModel


/-!
# Cross-trait Laplacian-penalized least squares

Individual-trait regression objectives combine normalized residual sums of squares with Lasso
or MCP penalties. Fixed summary effects and SNP-specific weights define a cross-trait penalty
and an augmented graph Laplacian. The main theorem identifies the expanded argmin, separates
minimizers at zero coupling, proves the pointwise MCP limit, establishes Lasso convexity for
nonnegative weights and tuning parameters, and identifies the Laplacian energy. Only upper
triangular individual weights are used; sample sizes are positive, and summary traits, SNPs,
and the sparsity tuning parameter may be absent or zero.

Source: W. Chung, J. Chen, C. Turman, S. Lindstrom, Z. Zhu, P.-R. Loh, P. Kraft and L. Liang,
"Efficient cross-trait penalized regression increases prediction accuracy in large cohorts
using secondary phenotypes", Nature Communications 10 (2019), Methods, "Prediction model",
"Sparsity penalty" and "Cross-trait penalty", Eqs. (1)–(3),
https://doi.org/10.1038/s41467-019-08535-0, PMCID PMC6361917.
-/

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

private theorem traitObjective_eq {K P M : ℕ} (d : Data K P M) (p : Sparsity)
    (lam1 : ℝ) (k : Fin K) (β : Fin P → ℝ) :
    traitObjective d p lam1 k β =
      (∑ i, (d.response k i - d.intercept k - ∑ j, d.design k i j * β j) ^ 2) /
        (2 * (d.n k : ℝ)) + ∑ j, coefficientPenalty p lam1 (β j) := by
  have hn : (2 * (d.n k : ℝ)) ≠ 0 := ne_of_gt
    (mul_pos zero_lt_two (Nat.cast_pos.mpr (d.sampleSize_pos k)))
  cases p with
  | lasso =>
      simp only [traitObjective, lasso, rss_eq_sum, mulVec, dotProduct,
        coefficientPenalty, ← Finset.mul_sum]
      field_simp [ne_of_gt (Nat.cast_pos.mpr (d.sampleSize_pos k) : (0 : ℝ) < d.n k)]
  | mcp γ => simp only [traitObjective, rss_eq_sum, mulVec, dotProduct]

private theorem objective_eq {K P M : ℕ} (d : Data K P M) (p : Sparsity)
    (lam1 lam2 : ℝ) (β : Fin K → Fin P → ℝ) :
    objective d p lam1 lam2 β =
      (∑ k, (∑ i, (d.response k i - d.intercept k -
        ∑ j, d.design k i j * β k j) ^ 2) / (2 * (d.n k : ℝ))) +
      (∑ k, ∑ j, coefficientPenalty p lam1 (β k j)) + crossTraitPenalty d lam2 β := by
  simp only [objective, traitObjective_eq, Finset.sum_add_distrib]

private theorem separation {K P M : ℕ} (d : Data K P M) (p : Sparsity)
    (lam1 : ℝ) (βhat : Fin K → Fin P → ℝ) :
    βhat ∈ estimates d p lam1 0 ↔
      ∀ k, IsMinOn (traitObjective d p lam1 k) Set.univ (βhat k) := by
  classical
  simp only [estimates, Set.mem_ofPred_eq, IsMinOn, IsMinFilter,
    Filter.eventually_principal, Set.mem_univ, true_implies, objective, crossTraitPenalty,
    zero_div, zero_mul, add_zero]
  constructor
  · intro h k v
    have h' := h (Function.update βhat k v)
    have he : (fun l => traitObjective d p lam1 l (Function.update βhat k v l)) =
        Function.update (fun l => traitObjective d p lam1 l (βhat l)) k
          (traitObjective d p lam1 k v) := by
      funext l
      by_cases hl : l = k
      · subst l; simp
      · simp [Function.update_of_ne hl]
    rw [he, Finset.sum_update_of_mem (Finset.mem_univ k)] at h'
    have hbase := Finset.sum_update_of_mem (Finset.mem_univ k)
      (fun l => traitObjective d p lam1 l (βhat l)) (traitObjective d p lam1 k (βhat k))
    simp only [Function.update_eq_self] at hbase
    rw [hbase] at h'
    exact (add_le_add_iff_right _).mp h'
  · intro h β
    exact Finset.sum_le_sum fun k _ => h k (β k)

private theorem coefficientPenalty_limit (lam1 t : ℝ) (hlam1 : 0 ≤ lam1) :
    Tendsto (fun γ : ℝ => coefficientPenalty (.mcp γ) lam1 t)
      atTop (𝓝 (lam1 * |t|)) := by
  rcases eq_or_lt_of_le hlam1 with hzero | hpos
  · subst lam1
    simp [coefficientPenalty]
  · have he : (fun γ : ℝ => coefficientPenalty (.mcp γ) lam1 t) =ᶠ[atTop]
        (fun γ => lam1 * |t| - |t| ^ 2 / 2 / γ) := by
      filter_upwards [eventually_ge_atTop (max 1 (|t| / lam1))] with γ hγ
      have hg : 0 < γ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hγ)
      have hu : |t| ≤ γ * lam1 :=
        (div_le_iff₀ hpos).mp ((le_max_right _ _).trans hγ)
      have hi : (∫ x in (0 : ℝ)..|t|, max (1 - x / (γ * lam1)) 0) =
          ∫ x in (0 : ℝ)..|t|, 1 - x / (γ * lam1) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (abs_nonneg t)] at hx
        exact max_eq_left (sub_nonneg.mpr ((div_le_one (mul_pos hg hpos)).mpr
          (hx.2.trans hu)))
      have hig : IntervalIntegrable (fun x : ℝ => x / (γ * lam1)) volume 0 |t| :=
        (continuous_id.div_const (γ * lam1)).intervalIntegrable _ _
      rw [coefficientPenalty, hi,
        intervalIntegral.integral_sub intervalIntegrable_const hig,
        intervalIntegral.integral_div, integral_id, intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, mul_one]
      field_simp
      ring
    apply Tendsto.congr' he.symm
    change Tendsto (fun γ : ℝ => lam1 * |t| - (|t| ^ 2 / 2) * γ⁻¹)
      atTop (𝓝 (lam1 * |t|))
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := lam1 * |t|)).sub
        ((tendsto_const_nhds (x := |t| ^ 2 / 2)).mul tendsto_inv_atTop_zero)

private theorem traitObjective_convex {K P M : ℕ} (d : Data K P M)
    (lam1 : ℝ) (hlam1 : 0 ≤ lam1) (k : Fin K) :
    ConvexOn ℝ Set.univ (fun β : Fin K → Fin P → ℝ => traitObjective d .lasso lam1 k (β k)) := by
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  have hn : 0 ≤ 2 * (d.n k : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have h := (convexOn_lasso (d.design k)
    (fun i => d.response k i - d.intercept k) (mul_nonneg hn hlam1)).2
    (Set.mem_univ (β k)) (Set.mem_univ (β' k)) ha hb hab
  simpa only [traitObjective, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_div, mul_div_assoc] using div_le_div_of_nonneg_right h hn

private theorem crossTraitPenalty_convex {K P M : ℕ} (d : Data K P M)
    (ha : ∀ j k k', k < k' → 0 ≤ d.individualWeight j k k')
    (hb : ∀ k m j, 0 ≤ d.summaryWeight k m j)
    (lam2 : ℝ) (hlam2 : 0 ≤ lam2) :
    ConvexOn ℝ Set.univ (crossTraitPenalty d lam2) := by
  refine ⟨convex_univ, fun β _ β' _ a b hapos hbpos hab => ?_⟩
  have hs : ∀ u v : ℝ, (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
    intro u v
    have hbn : b = 1 - a := by linarith
    rw [hbn] at hbpos ⊢
    nlinarith [mul_nonneg hapos hbpos, sq_nonneg (u - v),
      mul_nonneg (mul_nonneg hapos hbpos) (sq_nonneg (u - v))]
  have hi : ∀ k k', k < k' → ∀ j,
      d.individualWeight j k k' *
          ((a • β + b • β') k j - (a • β + b • β') k' j) ^ 2 ≤
        a * (d.individualWeight j k k' * (β k j - β k' j) ^ 2) +
        b * (d.individualWeight j k k' * (β' k j - β' k' j) ^ 2) := by
    intro k k' hkk j
    have h := mul_le_mul_of_nonneg_left (hs (β k j - β k' j) (β' k j - β' k' j))
      (ha j k k' hkk)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    convert h using 1 <;> ring
  have hj : ∀ k m j,
      d.summaryWeight k m j * ((a • β + b • β') k j - d.summary m j) ^ 2 ≤
        a * (d.summaryWeight k m j * (β k j - d.summary m j) ^ 2) +
        b * (d.summaryWeight k m j * (β' k j - d.summary m j) ^ 2) := by
    intro k m j
    have h := mul_le_mul_of_nonneg_left
      (hs (β k j - d.summary m j) (β' k j - d.summary m j)) (hb k m j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    convert h using 1
    · congr 2; nlinarith [congrArg (fun c => c * d.summary m j) hab]
    · ring
  have hsum := add_le_add
    (Finset.sum_le_sum (s := Finset.univ) fun k _ =>
      Finset.sum_le_sum (s := Finset.univ.filter (fun k' => k < k')) fun k' hk' =>
        Finset.sum_le_sum (s := Finset.univ) fun j _ => hi k k' (Finset.mem_filter.mp hk').2 j)
    (Finset.sum_le_sum (s := Finset.univ) fun k _ =>
      Finset.sum_le_sum (s := Finset.univ) fun m _ =>
        Finset.sum_le_sum (s := Finset.univ) fun j _ => hj k m j)
  have h := mul_le_mul_of_nonneg_left hsum (div_nonneg hlam2 (by norm_num : (0 : ℝ) ≤ 2))
  simp only [crossTraitPenalty, smul_eq_mul]
  convert h using 1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem graphWeights_symmetric {K P M : ℕ} (d : Data K P M) (j : Fin P) :
    (graphWeights d j)ᵀ = graphWeights d j := by
  ext u v
  cases u with
  | inl k =>
      cases v with
      | inl k' =>
          rcases lt_trichotomy k k' with h | h | h
          · simp [transpose_apply, graphWeights, h, not_lt_of_ge h.le]
          · subst k'; simp [transpose_apply, graphWeights]
          · simp [transpose_apply, graphWeights, h, not_lt_of_ge h.le]
      | inr m => rfl
  | inr m => cases v <;> rfl

private theorem laplacianEnergy_eq_local {K P M : ℕ} (d : Data K P M)
    (β : Fin K → Fin P → ℝ) (j : Fin P) :
    laplacianEnergy (graphWeights d j) (augmentedEffect d β j) =
      (∑ k, ∑ k' ∈ Finset.univ.filter (fun k' => k < k'),
        d.individualWeight j k k' * (β k j - β k' j) ^ 2) +
      ∑ k, ∑ m, d.summaryWeight k m j * (β k j - d.summary m j) ^ 2 := by
  classical
  have he : ∀ k k', graphWeights d j (.inl k) (.inl k') * (β k j - β k' j) ^ 2 =
      (if k < k' then d.individualWeight j k k' * (β k j - β k' j) ^ 2 else 0) +
      (if k' < k then d.individualWeight j k' k * (β k' j - β k j) ^ 2 else 0) := by
    intro k k'
    rcases lt_trichotomy k k' with h | h | h
    · simp [graphWeights, h, not_lt_of_ge h.le]
    · subst k'; simp [graphWeights]
    · simp [graphWeights, h, not_lt_of_ge h.le, sub_sq_comm]
  have hs : (∑ k, ∑ k', if k' < k then
      d.individualWeight j k' k * (β k' j - β k j) ^ 2 else 0) =
      ∑ k, ∑ k', if k < k' then
        d.individualWeight j k k' * (β k j - β k' j) ^ 2 else 0 :=
    Finset.sum_comm
  have hii : (∑ k, ∑ k', graphWeights d j (.inl k) (.inl k') *
      (β k j - β k' j) ^ 2) =
      2 * ∑ k, ∑ k' ∈ Finset.univ.filter (fun k' => k < k'),
        d.individualWeight j k k' * (β k j - β k' j) ^ 2 := by
    simp only [he, Finset.sum_add_distrib, hs, Finset.sum_filter]
    ring
  have his : (∑ k, ∑ m, graphWeights d j (.inl k) (.inr m) *
      (β k j - d.summary m j) ^ 2) =
      ∑ k, ∑ m, d.summaryWeight k m j * (β k j - d.summary m j) ^ 2 := rfl
  have hsi : (∑ m, ∑ k, graphWeights d j (.inr m) (.inl k) *
      (d.summary m j - β k j) ^ 2) =
      ∑ k, ∑ m, d.summaryWeight k m j * (β k j - d.summary m j) ^ 2 := by
    simp only [graphWeights, sub_sq_comm]
    rw [Finset.sum_comm]
  have hss : (∑ m, ∑ m', graphWeights d j (.inr m) (.inr m') *
      (d.summary m j - d.summary m' j) ^ 2) = 0 := by simp [graphWeights]
  rw [laplacianEnergy,
    (dotProduct_laplacian_mulVec_and_posDef_leroux (graphWeights_symmetric d j)).1]
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, augmentedEffect,
    Sum.elim_inl, Sum.elim_inr]
  rw [hii, his, hsi, hss]
  ring

private theorem crossTraitPenalty_eq {K P M : ℕ} (d : Data K P M)
    (lam2 : ℝ) (β : Fin K → Fin P → ℝ) :
    crossTraitPenalty d lam2 β =
      lam2 / 2 * ∑ j, laplacianEnergy (graphWeights d j) (augmentedEffect d β j) := by
  classical
  unfold crossTraitPenalty
  congr 1
  rw [Finset.sum_congr rfl (fun j _ => laplacianEnergy_eq_local d β j), Finset.sum_add_distrib]
  congr 1
  · conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
  · conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]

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
public theorem crossTrait_penalized_leastSquares {K P M : ℕ}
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
    := by
  classical
  have _ := hγ
  refine ⟨?_, separation d p lam1, ?_, ?_, crossTraitPenalty_eq d lam2⟩
  · dsimp only
    intro βhat
    have he : objective d p lam1 lam2 = fun β : Fin K → Fin P → ℝ =>
        (∑ k, (∑ i, (d.response k i - d.intercept k -
          ∑ j, d.design k i j * β k j) ^ 2) / (2 * (d.n k : ℝ))) +
        (∑ k, ∑ j, coefficientPenalty p lam1 (β k j)) + crossTraitPenalty d lam2 β :=
      funext (objective_eq d p lam1 lam2)
    simp only [estimates, Set.mem_ofPred_eq, he]
  · intro β
    have h := tendsto_finsetSum Finset.univ fun k _ =>
      tendsto_finsetSum Finset.univ fun j _ => coefficientPenalty_limit lam1 (β k j) hlam1
    simpa only [← Finset.mul_sum] using h
  · have ht : ConvexOn ℝ Set.univ
        (fun β : Fin K → Fin P → ℝ => ∑ k, traitObjective d .lasso lam1 k (β k)) := by
      refine ⟨convex_univ, fun β hβ β' hβ' a b ha' hb' hab => ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ =>
        (traitObjective_convex d lam1 hlam1 k).2 hβ hβ' ha' hb' hab
    exact ht.add (crossTraitPenalty_convex d ha hb lam2 hlam2)


end WantedExt.Biology.CrossTraitLaplacianWanted
