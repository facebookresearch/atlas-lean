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

end WantedExt.Biology.FuzzyKnnSpikeGraphWanted
