/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Fuzzy k-nearest-neighbour graph of spike waveforms

Lee et al. (2021) build a fuzzy `k`-nearest-neighbour graph on normalized, trough-aligned
average extracellular action-potential waveforms of single units, with a metric `d` on waveform
space. For each unit `i` with `k ≥ 3` nearest neighbours, write `ρᵢ` for the least positive
distance from `xᵢ` to one of its neighbours. If at least one neighbour lies at positive distance
and fewer than `log₂ k` neighbours lie within distance `ρᵢ`, the function
`σ ↦ ∑ exp(-max(0, d(xᵢ,xⱼ) - ρᵢ)/σ)` over the `k` neighbours increases strictly and continuously
on `(0, ∞)` from the number of neighbours within distance `ρᵢ` (as `σ → 0⁺`) towards `k`
(as `σ → ∞`), so a unique `σᵢ > 0` makes it equal `log₂ k`. Directed edge weights
`a_{ij} = exp(-max(0, d(xᵢ,xⱼ) - ρᵢ)/σᵢ)` for `xⱼ` among the `k` neighbours of `xᵢ` (and `0`
otherwise) are symmetrized by the probabilistic union `B = A + Aᵀ - A ∘ Aᵀ`,
`b_{ij} = 1 - (1 - a_{ij})(1 - a_{ji})`; then `B` is symmetric with entries in `[0, 1]`,
`b_{ij} ≥ max(a_{ij}, a_{ji})`, and every point is joined to at least one other point, a nearest
neighbour at positive distance, by an edge of weight `1`.

The neighbour sets below are the page's `k`-nearest sets, recorded as `k`-element finsets; the
conclusions use only the listed hypotheses. Waveform space is any pseudometric space, so duplicate
waveforms at distance `0` are allowed. Not recorded as formal claims: the remark that `B` need
not be connected (two well-separated groups can keep all `k` neighbours in-group), the remark
that without the count hypothesis the scale need not exist (equal positive neighbour distances
make the sum identically `k`), and the downstream Louvain community detection and display
embedding, which are applications rather than statements about the construction.

Sources: E. K. Lee, H. Balasubramanian, A. Tsolias, S. U. Anakwe, M. Medalla, K. V. Shenoy and
C. Chandrasekaran, "Non-linear dimensionality reduction on extracellular waveforms reveals cell
type diversity in premotor cortex", eLife 10 (2021), e67490,
`https://doi.org/10.7554/eLife.67490`, PMCID PMC8452311. Methods, sections on graph construction
and Louvain community detection. The paper writes the edge weight as a sum over neighbours; the
per-edge form above is the one used to build `A`.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace WantedExt.Biology.FuzzyKnnSpikeGraphWanted

open Filter Topology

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

/-- **Fuzzy k-nearest-neighbour graph of spike waveforms** (Lee et al. 2021). Let `xᵢ` be
waveforms in a pseudometric space with `k ≥ 3` neighbours each, at least one neighbour of each
point at positive distance, and fewer than `log₂ k` neighbours within distance `ρᵢ`. Then at
each `i` the scale function is strictly increasing and continuous on `(0, ∞)`, tends to the
number of neighbours within distance `ρᵢ` as `σ → 0⁺` and to `k` as `σ → ∞`, and takes the
value `log₂ k` at a unique `σᵢ > 0`; for any per-point scales solving the equation, the directed
weights lie in `[0, 1]` and the symmetrized graph `B` is symmetric with entries in `[0, 1]`,
dominates `max(a_{pq}, a_{qp})` entrywise, and joins every point to a distinct neighbouring
point attaining `ρ`, at positive distance, by an edge of weight `1`.

Source: E. K. Lee et al., "Non-linear dimensionality reduction on extracellular waveforms
reveals cell type diversity in premotor cortex", eLife 10 (2021), e67490,
`https://doi.org/10.7554/eLife.67490`. -/
public theorem_wanted exists_unique_localScale_and_fuzzyGraph
    {N : ℕ} {X : Type*} [PseudoMetricSpace X]
    (x : Fin N → X) (nbrs : Fin N → Finset (Fin N)) (k : ℕ) (hk : 3 ≤ k)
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
        (∀ p q, dirMatrix x nbrs hpos σ p q ∈ Set.Icc (0 : ℝ) 1)
        ∧ (∀ p q, fuzzyGraph x nbrs hpos σ p q = fuzzyGraph x nbrs hpos σ q p)
        ∧ (∀ p q, fuzzyGraph x nbrs hpos σ p q ∈ Set.Icc (0 : ℝ) 1)
        ∧ (∀ p q, max (dirMatrix x nbrs hpos σ p q) (dirMatrix x nbrs hpos σ q p) ≤
            fuzzyGraph x nbrs hpos σ p q)
        ∧ ∀ p, ∃ j, j ∈ nbrs p ∧ j ≠ p ∧ 0 < dist (x p) (x j) ∧
            dist (x p) (x j) = localScale x nbrs p (hpos p) ∧
            fuzzyGraph x nbrs hpos σ p j = 1)

end WantedExt.Biology.FuzzyKnnSpikeGraphWanted
