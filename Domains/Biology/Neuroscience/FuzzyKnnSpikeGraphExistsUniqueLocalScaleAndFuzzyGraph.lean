/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fuzzy k-nearest-neighbour graph of spike waveforms

The positive-distance neighbour sets `posNbrs`, the local scales `localScale` (`ρᵢ`), the scale
sums `scaleSum`, the directed weight matrix `dirMatrix` (`A`), its probabilistic-union
symmetrization `symMatrix`, and the fuzzy graph `fuzzyGraph` (`B`).

`exists_unique_localScale_and_fuzzyGraph` shows that, for `k` neighbours per point, each point
having a neighbour at positive distance and fewer than `log₂ k` neighbours within `ρᵢ`, and
scales `σᵢ > 0` solving the scale equation at every point, the directed weights lie in `[0, 1]`,
the fuzzy graph `B` is symmetric, and every point is joined by an edge of weight `1` to a
neighbour at the positive distance `ρᵢ`.

`localScale_properties_and_fuzzyGraph_bounds` shows, under the same hypotheses, that each scale
sum is strictly increasing and continuous in `σ > 0`, tends to the number of neighbours within
`ρᵢ` as `σ → 0⁺` and to `k` as `σ → ∞`, so that the scale equation has exactly one positive
solution; for such scales the fuzzy weights lie in `[0, 1]` and dominate both directed weights.

Sources: E. K. Lee, H. Balasubramanian, A. Tsolias, S. U. Anakwe, M. Medalla, K. V. Shenoy and
C. Chandrasekaran, "Non-linear dimensionality reduction on extracellular waveforms reveals cell
type diversity in premotor cortex", eLife 10 (2021), e67490,
`https://doi.org/10.7554/eLife.67490`, PMCID PMC8452311: Appendix 1, "UMAP dimensionality
reduction", "Graph construction", and Appendix 1, "Louvain method for community detection", for
the formulas; the legend of Figure 2 and, in the Materials and methods, "A step-by-step guide to
UMAP and Louvain clustering in WaveMAP" (Figure 2A–ii.b, ii.d and ii.e) for the weights in
`[0, 1]`, the symmetry of `B` and the weight-`1` edge. Appendix 1 writes the edge weight as a sum
over neighbours; the per-edge form `a_{ij} = exp(-max(0, d(xᵢ, xⱼ) - ρᵢ)/σᵢ)` of `dirMatrix`
is the one the legend of Figure 2 describes and the one used to build `A`.
-/

@[expose] public section

namespace WantedExt.Biology.FuzzyKnnSpikeGraphWanted

/-- The neighbours of `i` lying at positive distance from `x i`. -/
noncomputable def posNbrs {N : ℕ} {X : Type*} [PseudoMetricSpace X] (x : Fin N → X)
    (nbrs : Fin N → Finset (Fin N)) (i : Fin N) : Finset (Fin N) :=
  (nbrs i).filter (fun j => 0 < dist (x i) (x j))

/-- Local scale `ρᵢ`: the least positive distance from `xᵢ` to one of its neighbours. -/
noncomputable def localScale {N : ℕ} {X : Type*} [PseudoMetricSpace X] (x : Fin N → X)
    (nbrs : Fin N → Finset (Fin N)) (i : Fin N)
    (h : (posNbrs x nbrs i).Nonempty) : ℝ :=
  (posNbrs x nbrs i).inf' h (fun j => dist (x i) (x j))

/-- The scale equation's left-hand side at `i`:
`σ ↦ ∑_{j ∈ nbrs i} exp(-max(0, d(xᵢ,xⱼ) - ρᵢ)/σ)`. -/
noncomputable def scaleSum {N : ℕ} {X : Type*} [PseudoMetricSpace X] (x : Fin N → X)
    (nbrs : Fin N → Finset (Fin N)) (i : Fin N)
    (h : (posNbrs x nbrs i).Nonempty) (σ : ℝ) : ℝ :=
  ∑ j ∈ nbrs i, Real.exp (-(max 0 (dist (x i) (x j) - localScale x nbrs i h) / σ))

/-- Directed edge weights: `a_{pj} = exp(-max(0, d(x_p,xⱼ) - ρ_p)/σ_p)` for `j` among the
neighbours of `p`, and `0` otherwise. -/
noncomputable def dirMatrix {N : ℕ} {X : Type*} [PseudoMetricSpace X] (x : Fin N → X)
    (nbrs : Fin N → Finset (Fin N)) (h : ∀ p, (posNbrs x nbrs p).Nonempty)
    (σ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun p j =>
    if j ∈ nbrs p then
      Real.exp (-(max 0 (dist (x p) (x j) - localScale x nbrs p (h p)) / σ p))
    else 0

/-- Probabilistic-union symmetrization: `b_{pq} = 1 - (1 - a_{pq})(1 - a_{qp})`, i.e.
`B = A + Aᵀ - A ∘ Aᵀ` with `∘` the entrywise product. -/
noncomputable def symMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun p q => 1 - (1 - A p q) * (1 - A q p)

/-- The fuzzy graph `B`: `dirMatrix` symmetrized by `symMatrix`. -/
noncomputable def fuzzyGraph {N : ℕ} {X : Type*} [PseudoMetricSpace X] (x : Fin N → X)
    (nbrs : Fin N → Finset (Fin N)) (h : ∀ p, (posNbrs x nbrs p).Nonempty)
    (σ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  symMatrix (dirMatrix x nbrs h σ)

/-- Directed weights lie in `[0, 1]` when every scale is positive. -/
private theorem dirMatrix_mem_Icc {N : ℕ} {X : Type*} [PseudoMetricSpace X]
    (x : Fin N → X) (nbrs : Fin N → Finset (Fin N))
    (h : ∀ p, (posNbrs x nbrs p).Nonempty) (σ : Fin N → ℝ)
    (hσ : ∀ i, 0 < σ i) (p q : Fin N) :
    dirMatrix x nbrs h σ p q ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [dirMatrix, Matrix.of_apply]
  by_cases hmem : q ∈ nbrs p
  · rw [ite_eq_left hmem]
    refine ⟨Real.exp_nonneg _, ?_⟩
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (le_max_left 0 _) (le_of_lt (hσ p)))
  · rw [ite_eq_right hmem]
    exact ⟨le_refl 0, zero_le_one⟩

/-- The probabilistic-union symmetrization of any matrix is symmetric. -/
private theorem symMatrix_symm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N) :
    symMatrix A p q = symMatrix A q p := by
  simp only [symMatrix, Matrix.of_apply]
  ring

/-- The fuzzy graph is symmetric. -/
private theorem fuzzyGraph_symm {N : ℕ} {X : Type*} [PseudoMetricSpace X]
    (x : Fin N → X) (nbrs : Fin N → Finset (Fin N))
    (h : ∀ p, (posNbrs x nbrs p).Nonempty) (σ : Fin N → ℝ) (p q : Fin N) :
    fuzzyGraph x nbrs h σ p q = fuzzyGraph x nbrs h σ q p :=
  symMatrix_symm (dirMatrix x nbrs h σ) p q

/-- Some neighbour of `p` lies at the positive distance `ρₚ` from `x p`. -/
private theorem exists_nbr_dist_eq_localScale {N : ℕ} {X : Type*} [PseudoMetricSpace X]
    (x : Fin N → X) (nbrs : Fin N → Finset (Fin N))
    (h : ∀ p, (posNbrs x nbrs p).Nonempty) (p : Fin N) :
    ∃ j, j ∈ nbrs p ∧ j ≠ p ∧ 0 < dist (x p) (x j) ∧
      dist (x p) (x j) = localScale x nbrs p (h p) := by
  obtain ⟨j, hjmem, hjeq⟩ :=
    Finset.exists_mem_eq_inf' (h p) (fun j => dist (x p) (x j))
  simp only [posNbrs, Finset.mem_filter] at hjmem
  obtain ⟨hj_nbrs, hj_pos⟩ := hjmem
  have hdist : dist (x p) (x j) = localScale x nbrs p (h p) := hjeq.symm
  have hne : j ≠ p := by
    rintro rfl
    rw [dist_self] at hj_pos
    exact lt_irrefl 0 hj_pos
  exact ⟨j, hj_nbrs, hne, hj_pos, hdist⟩

/-- The directed weight to a neighbour at distance `ρₚ` equals `1`. -/
private theorem dirMatrix_eq_one_of_dist_eq {N : ℕ} {X : Type*} [PseudoMetricSpace X]
    (x : Fin N → X) (nbrs : Fin N → Finset (Fin N))
    (h : ∀ p, (posNbrs x nbrs p).Nonempty) (σ : Fin N → ℝ)
    (p j : Fin N) (hj : j ∈ nbrs p)
    (hdist : dist (x p) (x j) = localScale x nbrs p (h p)) :
    dirMatrix x nbrs h σ p j = 1 := by
  simp only [dirMatrix, Matrix.of_apply]
  rw [ite_eq_left hj, hdist, sub_self, max_eq_right (le_refl 0), zero_div, neg_zero,
    Real.exp_zero]

/-- A directed weight of `1` gives a fuzzy-graph weight of `1`. -/
private theorem fuzzyGraph_eq_one_of_dirMatrix_eq_one {N : ℕ} {X : Type*}
    [PseudoMetricSpace X] (x : Fin N → X) (nbrs : Fin N → Finset (Fin N))
    (h : ∀ p, (posNbrs x nbrs p).Nonempty) (σ : Fin N → ℝ) (p j : Fin N)
    (hA : dirMatrix x nbrs h σ p j = 1) :
    fuzzyGraph x nbrs h σ p j = 1 := by
  simp only [fuzzyGraph, symMatrix, Matrix.of_apply]
  rw [hA]
  ring

set_option linter.unusedVariables false in
/-- **Fuzzy k-nearest-neighbour graph of spike waveforms** (Lee et al. 2021). Let `xᵢ` be
waveforms in a pseudometric space, each with a set of `k` neighbours, let
`ρᵢ = min {d(xᵢ, xⱼ) : xⱼ a neighbour of xᵢ, d(xᵢ, xⱼ) > 0}`, and assume that every point has a
neighbour at positive distance and that fewer than `log₂ k` of its neighbours lie within distance
`ρᵢ`. For any scales `σᵢ > 0` with `∑ⱼ exp(-max(0, d(xᵢ, xⱼ) - ρᵢ)/σᵢ) = log₂ k` over the
neighbours of each `xᵢ`, let `a_{ij} = exp(-max(0, d(xᵢ, xⱼ) - ρᵢ)/σᵢ)` for `xⱼ` a neighbour of
`xᵢ` and `a_{ij} = 0` otherwise, and `B = A + Aᵀ - A ∘ Aᵀ`, that is
`b_{ij} = 1 - (1 - a_{ij})(1 - a_{ji})`. Then every `a_{ij}` lies in `[0, 1]`, `B` is symmetric,
and every point `xᵢ` is joined by an edge of weight `1` in `B` to a neighbour `xⱼ ≠ xᵢ` at the
positive distance `ρᵢ`.

The source takes a metric `d`, the `k` nearest neighbours of each point, and `ρᵢ` and `σᵢ` as
given, without stating these assumptions.

Source: E. K. Lee et al., "Non-linear dimensionality reduction on extracellular waveforms
reveals cell type diversity in premotor cortex", eLife 10 (2021), e67490,
`https://doi.org/10.7554/eLife.67490`: Appendix 1, "UMAP dimensionality reduction", "Graph
construction", for `ρᵢ`, `σᵢ`, the weights and `B`; the legend of Figure 2 ("The 1-nearest
neighbors are connected by en edge of weight 1.0", "These edges, a and b, are made symmetric
according to a+b−a⋅b") and, in the Materials and methods, "A step-by-step guide to UMAP and
Louvain clustering in WaveMAP", Figure 2A–ii.b, ii.d and ii.e ("This ensures that every point is
connected to at least one other point", "an asymmetric directed graph with edge weights between
zero and one", "a graph that now has symmetric edge weights") for the weights in `[0, 1]`, the
symmetry of `B` and the weight-`1` edge. -/
public theorem exists_unique_localScale_and_fuzzyGraph
    {N : ℕ} {X : Type*} [PseudoMetricSpace X]
    (x : Fin N → X) (nbrs : Fin N → Finset (Fin N)) (k : ℕ)
    (hcard : ∀ i, (nbrs i).card = k)
    (hpos : ∀ p, (posNbrs x nbrs p).Nonempty)
    (hcount : ∀ p, (((nbrs p).filter
      (fun j => dist (x p) (x j) ≤ localScale x nbrs p (hpos p))).card : ℝ) <
      Real.logb 2 (k : ℝ)) :
    ∀ σ : Fin N → ℝ,
      (∀ i, 0 < σ i ∧ scaleSum x nbrs i (hpos i) (σ i) = Real.logb 2 (k : ℝ)) →
      (∀ p q, dirMatrix x nbrs hpos σ p q ∈ Set.Icc (0 : ℝ) 1)
      ∧ (∀ p q, fuzzyGraph x nbrs hpos σ p q = fuzzyGraph x nbrs hpos σ q p)
      ∧ ∀ p, ∃ j, j ∈ nbrs p ∧ j ≠ p ∧ 0 < dist (x p) (x j) ∧
          dist (x p) (x j) = localScale x nbrs p (hpos p) ∧
          fuzzyGraph x nbrs hpos σ p j = 1 := by
  intro σ hσ
  have hσpos : ∀ i, 0 < σ i := fun i => (hσ i).1
  refine ⟨fun p q => dirMatrix_mem_Icc x nbrs hpos σ hσpos p q, ?_, ?_⟩
  · exact fun p q => fuzzyGraph_symm x nbrs hpos σ p q
  · intro p
    obtain ⟨j, hj_nbrs, hne, hj_pos, hdist⟩ :=
      exists_nbr_dist_eq_localScale x nbrs hpos p
    have hA : dirMatrix x nbrs hpos σ p j = 1 :=
      dirMatrix_eq_one_of_dist_eq x nbrs hpos σ p j hj_nbrs hdist
    have hB : fuzzyGraph x nbrs hpos σ p j = 1 :=
      fuzzyGraph_eq_one_of_dirMatrix_eq_one x nbrs hpos σ p j hA
    exact ⟨j, hj_nbrs, hne, hj_pos, hdist, hB⟩

open Filter Topology

/-- **The local scales and the bounds of the fuzzy k-nearest-neighbour graph of spike
waveforms.** Let `xᵢ` be waveforms in a pseudometric space, each with a set of `k` neighbours,
let `ρᵢ = min {d(xᵢ, xⱼ) : xⱼ a neighbour of xᵢ, d(xᵢ, xⱼ) > 0}`, and assume that every point
has a neighbour at positive distance and that fewer than `log₂ k` of its neighbours lie within
distance `ρᵢ`; then `k ≥ 3`, since the neighbour at distance `ρᵢ` is one of those within distance
`ρᵢ`, so that `1 < log₂ k`. Then at each `i` the function
`σ ↦ ∑ⱼ exp(-max(0, d(xᵢ, xⱼ) - ρᵢ)/σ)` over the neighbours of `xᵢ` is strictly increasing and
continuous on `(0, ∞)`, tends to the number of neighbours within distance `ρᵢ` as `σ → 0⁺` and to
`k` as `σ → ∞`, and takes the value `log₂ k` at a unique `σᵢ > 0`. For any scales `σᵢ > 0`
solving these equations, with `a_{ij}` and `B = A + Aᵀ - A ∘ Aᵀ` as in
`exists_unique_localScale_and_fuzzyGraph`, every entry of `B` lies in `[0, 1]` and
`b_{ij} ≥ max(a_{ij}, a_{ji})`.

Derived here, not stated in the source: E. K. Lee et al., "Non-linear dimensionality reduction on
extracellular waveforms reveals cell type diversity in premotor cortex", eLife 10 (2021), e67490,
`https://doi.org/10.7554/eLife.67490`, Appendix 1, "UMAP dimensionality reduction", "Graph
construction", set `σᵢ` "such that" the equation holds, without stating that it has a solution or
a unique one, and state no bounds on the entries of `B`. -/
public theorem localScale_properties_and_fuzzyGraph_bounds
    {N : ℕ} {X : Type*} [PseudoMetricSpace X]
    (x : Fin N → X) (nbrs : Fin N → Finset (Fin N)) (k : ℕ)
    (hcard : ∀ i, (nbrs i).card = k)
    (hpos : ∀ p, (posNbrs x nbrs p).Nonempty)
    (hcount : ∀ p, (((nbrs p).filter
      (fun j => dist (x p) (x j) ≤ localScale x nbrs p (hpos p))).card : ℝ) <
      Real.logb 2 (k : ℝ)) :
    (∀ i, StrictMonoOn (scaleSum x nbrs i (hpos i)) (Set.Ioi (0 : ℝ)))
    ∧ (∀ i, ContinuousOn (scaleSum x nbrs i (hpos i)) (Set.Ioi (0 : ℝ)))
    ∧ (∀ i, Tendsto (scaleSum x nbrs i (hpos i)) (𝓝[>] (0 : ℝ))
        (𝓝 ((((nbrs i).filter
          (fun j => dist (x i) (x j) ≤ localScale x nbrs i (hpos i))).card : ℝ))))
    ∧ (∀ i, Tendsto (scaleSum x nbrs i (hpos i)) atTop (𝓝 (k : ℝ)))
    ∧ (∀ i, ∃! σ : ℝ, 0 < σ ∧ scaleSum x nbrs i (hpos i) σ = Real.logb 2 (k : ℝ))
    ∧ (∀ σ : Fin N → ℝ,
        (∀ i, 0 < σ i ∧ scaleSum x nbrs i (hpos i) (σ i) = Real.logb 2 (k : ℝ)) →
        (∀ p q, fuzzyGraph x nbrs hpos σ p q ∈ Set.Icc (0 : ℝ) 1)
        ∧ ∀ p q, max (dirMatrix x nbrs hpos σ p q) (dirMatrix x nbrs hpos σ q p) ≤
            fuzzyGraph x nbrs hpos σ p q) := by
  -- Write `c i j = max 0 (d(xᵢ, xⱼ) - ρᵢ) ≥ 0`, so that `scaleSum` is `∑ⱼ exp(-cᵢⱼ/σ)`.
  have hc0 (i j : Fin N) :
      0 ≤ max 0 (dist (x i) (x j) - localScale x nbrs i (hpos i)) := le_max_left _ _
  have hc_eq (i j : Fin N) :
      max 0 (dist (x i) (x j) - localScale x nbrs i (hpos i)) = 0 ↔
        dist (x i) (x j) ≤ localScale x nbrs i (hpos i) := by
    rw [max_eq_left_iff, sub_nonpos]
  -- `k > 0` and `log₂ k < k`, since fewer than `log₂ k` neighbours lie within `ρᵢ`.
  have hlog (i : Fin N) : Real.logb 2 (k : ℝ) < k := by
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · have := hcount i
        rw [h] at this
        simp only [Nat.cast_zero, Real.logb_zero] at this
        exact absurd this (not_lt.mpr (Nat.cast_nonneg _))
      · exact h
    have h1 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    calc Real.logb 2 (k : ℝ) < Real.logb 2 ((2 : ℝ) ^ k) :=
          Real.logb_lt_logb (by norm_num) (by exact_mod_cast hk) h1
      _ = k := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  -- Some neighbour of each point lies beyond its local scale.
  have hfar (i : Fin N) :
      ∃ j ∈ nbrs i, 0 < max 0 (dist (x i) (x j) - localScale x nbrs i (hpos i)) := by
    by_contra hne
    simp only [not_exists, not_and, not_lt] at hne
    have hall : (nbrs i).filter
        (fun j => dist (x i) (x j) ≤ localScale x nbrs i (hpos i)) = nbrs i := by
      refine Finset.filter_true_of_mem fun j hj => (hc_eq i j).1 ?_
      exact le_antisymm (hne j hj) (hc0 i j)
    have := hcount i
    rw [hall, hcard] at this
    exact absurd (this.trans (hlog i)) (lt_irrefl _)
  have hmono (i : Fin N) : StrictMonoOn (scaleSum x nbrs i (hpos i)) (Set.Ioi (0 : ℝ)) := by
    intro σ hσ τ hτ hστ
    simp only [Set.mem_Ioi] at hσ hτ
    obtain ⟨j₀, hj₀, hcj₀⟩ := hfar i
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, hj₀, ?_⟩
    · exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (hc0 i j) hσ hστ.le))
    · exact Real.exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_left hcj₀ hσ hστ))
  have hcont (i : Fin N) : ContinuousOn (scaleSum x nbrs i (hpos i)) (Set.Ioi (0 : ℝ)) := by
    unfold scaleSum
    refine continuousOn_finsetSum _ fun j _ => Real.continuous_exp.comp_continuousOn ?_
    exact (continuousOn_const.div continuousOn_id fun σ hσ => ne_of_gt hσ).neg
  have hzero (i : Fin N) : Tendsto (scaleSum x nbrs i (hpos i)) (𝓝[>] (0 : ℝ))
      (𝓝 ((((nbrs i).filter
        (fun j => dist (x i) (x j) ≤ localScale x nbrs i (hpos i))).card : ℝ))) := by
    have hlim : ((((nbrs i).filter
        (fun j => dist (x i) (x j) ≤ localScale x nbrs i (hpos i))).card : ℝ)) =
        ∑ j ∈ nbrs i,
          if max 0 (dist (x i) (x j) - localScale x nbrs i (hpos i)) = 0 then 1 else 0 := by
      rw [Finset.sum_boole]
      simp only [hc_eq]
    rw [hlim]
    unfold scaleSum
    refine tendsto_finsetSum _ fun j _ => ?_
    by_cases hc : max 0 (dist (x i) (x j) - localScale x nbrs i (hpos i)) = 0
    · simp only [hc, zero_div, neg_zero, Real.exp_zero, ite_true]
      exact tendsto_const_nhds
    · have hcpos := lt_of_le_of_ne (hc0 i j) (Ne.symm hc)
      have h1 : Tendsto (fun σ : ℝ => max 0 (dist (x i) (x j) - localScale x nbrs i (hpos i)) *
          σ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.const_mul_atTop hcpos
      have h2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
      simpa [hc, div_eq_mul_inv, Function.comp_def] using h2
  have htop (i : Fin N) : Tendsto (scaleSum x nbrs i (hpos i)) atTop (𝓝 (k : ℝ)) := by
    have hk : (k : ℝ) = ∑ j ∈ nbrs i, Real.exp (-0) := by simp [hcard]
    rw [hk]
    unfold scaleSum
    refine tendsto_finsetSum _ fun j _ => ?_
    exact (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.div_atTop tendsto_id).neg
  refine ⟨hmono, hcont, hzero, htop, fun i => ?_, fun σ hσ => ?_⟩
  · -- The scale equation has a solution by the intermediate value theorem, unique by
    -- strict monotonicity.
    obtain ⟨σ₁, hσ₁, hσ₁pos⟩ := (((hzero i).eventually (gt_mem_nhds (hcount i))).and
      self_mem_nhdsWithin).exists
    obtain ⟨σ₂, hσ₂, hσ₁₂⟩ := (((htop i).eventually (lt_mem_nhds (hlog i))).and
      (eventually_ge_atTop σ₁)).exists
    have hpos₁ : (0 : ℝ) < σ₁ := hσ₁pos
    obtain ⟨σ, hσmem, hσeq⟩ := intermediate_value_Icc hσ₁₂
      ((hcont i).mono fun t ht => lt_of_lt_of_le hpos₁ ht.1) ⟨hσ₁.le, hσ₂.le⟩
    refine ⟨σ, ⟨lt_of_lt_of_le hpos₁ hσmem.1, hσeq⟩, fun τ hτ => ?_⟩
    exact (hmono i).injOn hτ.1 (lt_of_lt_of_le hpos₁ hσmem.1) (hτ.2.trans hσeq.symm)
  · -- `b_pq = 1 - (1 - a_pq)(1 - a_qp)` with `a_pq, a_qp ∈ [0, 1]`.
    have hσpos : ∀ i, 0 < σ i := fun i => (hσ i).1
    have hfuz (p q : Fin N) : fuzzyGraph x nbrs hpos σ p q =
        1 - (1 - dirMatrix x nbrs hpos σ p q) * (1 - dirMatrix x nbrs hpos σ q p) := by
      simp only [fuzzyGraph, symMatrix, Matrix.of_apply]
    refine ⟨fun p q => ?_, fun p q => ?_⟩
    · obtain ⟨ha0, ha1⟩ := dirMatrix_mem_Icc x nbrs hpos σ hσpos p q
      obtain ⟨hb0, hb1⟩ := dirMatrix_mem_Icc x nbrs hpos σ hσpos q p
      rw [hfuz]
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb1)]
    · obtain ⟨ha0, ha1⟩ := dirMatrix_mem_Icc x nbrs hpos σ hσpos p q
      obtain ⟨hb0, hb1⟩ := dirMatrix_mem_Icc x nbrs hpos σ hσpos q p
      rw [hfuz]
      exact max_le (by nlinarith [mul_nonneg (sub_nonneg.2 ha1) hb0])
        (by nlinarith [mul_nonneg ha0 (sub_nonneg.2 hb1)])

end WantedExt.Biology.FuzzyKnnSpikeGraphWanted
