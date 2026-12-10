/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order.Basic

/-!
# Local and global PageRank centralities of multilayer networks

The MultiCens centrality measures on a multi-tissue gene network, viewed as a
multilayer network with `L` layers (tissues) over `n` genes, and their
convergence theorem: each fixed-point equation has a unique solution, reached
by its defining iteration from any starting vector.
-/

@[expose] public section

namespace WantedExt.Biology.MultilayerPageRankWanted

open scoped Topology Matrix ENNReal

/-- The all-ones vector on the `n * L` gene-tissue nodes. -/
def allOnesVec (n L : ℕ) : Fin n × Fin L → ℝ := fun _ => 1

open Classical in
/-- The restriction `1⁽ⁱ⁾` of the all-ones vector to layer `i`: one on the
nodes of layer `i`, zero elsewhere. -/
def layerIndicator (n L : ℕ) (i : Fin L) : Fin n × Fin L → ℝ :=
  fun x => if x.2 = i then 1 else 0

open Classical in
/-- The matrix `A⁽ⁱ⁾`: the matrix `A` with all column blocks except block `i`
set to zero. -/
def colBlockZero (n L : ℕ) (A : Matrix (Fin n × Fin L) (Fin n × Fin L) ℝ)
    (i : Fin L) : Matrix (Fin n × Fin L) (Fin n × Fin L) ℝ :=
  fun x y => if y.2 = i then A x y else 0

open Classical in
/-- The indicator `1_{Q}` of a set `Q` of query genes in layer `i`: one on
the nodes `(g, i)` with `g ∈ Q`, zero elsewhere. -/
def queryIndicator (n L : ℕ) (i : Fin L) (Q : Finset (Fin n)) :
    Fin n × Fin L → ℝ :=
  fun x => if x.2 = i ∧ x.1 ∈ Q then 1 else 0

/-- The spectral radius `ρ(M)` of a real matrix, via its complexification. -/
noncomputable def matrixSpectralRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (M.map (algebraMap ℝ ℂ))

/-- **Convergence of the MultiCens multilayer centralities.** On a multilayer
network with `L` layers over `n` genes (`N = n * L` gene-tissue nodes, indexed
here by `Fin n × Fin L`), let the supra-adjacency matrix split as `M = A + C`
with `A` block-diagonal (within-layer edges) and `C` having zero diagonal
blocks (between-layer edges), entrywise nonnegative, with `ρ(M) ≤ 1`. For
damping `0 ≤ p < 1`, each of the seven fixed-point equations below — versatility
`x`, local centrality `l`, per-layer local centrality `lᵢ`, global centrality `g`
(given `l`), layer-specific centrality `gᵢ` (given `lᵢ`), local-set centrality
`s` and query-set centrality `q` (given `s`) — has a unique solution, and its
defining iteration `y ↦ p * B * y + c` converges to that solution from any
starting vector.

The hypotheses `0 < n` and `0 < L` (nonempty gene set and tissue set) and the
block structure of `A` and `C` are the page's setup, made explicit. The source's
Theorem 1 asserts convergence of the centralities of Eqs 5-10 for an undirected
network, and its proof takes `A + C` to be row stochastic; the hypothesis
`ρ(M) ≤ 1`, the versatility equation and uniqueness make this statement a more
general form of it.

Source: T. Kumar, R. Sethuraman, S. Mitra, B. Ravindran, M. Narayanan,
"MultiCens: Multilayer network centrality measures to uncover molecular
mediators of tissue-tissue communication", PLoS Computational Biology (2023),
Methods Eqs. 1-10, Lemmas 1-4 and Theorem 1 (convergence),
https://doi.org/10.1371/journal.pcbi.1011022. -/
theorem_wanted multicens_convergence
    (n L : ℕ) (hn : 0 < n) (hL : 0 < L)
    (A C : Matrix (Fin n × Fin L) (Fin n × Fin L) ℝ)
    (hA_nonneg : ∀ x y, 0 ≤ A x y)
    (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hA_block : ∀ x y, x.2 ≠ y.2 → A x y = 0)
    (hC_block : ∀ x y, x.2 = y.2 → C x y = 0)
    (hρ : matrixSpectralRadius (A + C) ≤ 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (∃! x : Fin n × Fin L → ℝ,
      (x = p • ((A + C) *ᵥ x) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) ∧
      (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • ((A + C) *ᵥ y) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L)^[k] y0)
        Filter.atTop (𝓝 x))) ∧
    (∃! l : Fin n × Fin L → ℝ,
      (l = p • (A *ᵥ l) + ((1 - p) / (n : ℝ)) • allOnesVec n L) ∧
      (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • (A *ᵥ y) +
          ((1 - p) / (n : ℝ)) • allOnesVec n L)^[k] y0)
        Filter.atTop (𝓝 l))) ∧
    (∀ i : Fin L, ∃! li : Fin n × Fin L → ℝ,
      (li = p • ((colBlockZero n L A i) *ᵥ li) +
        ((1 - p) / (n : ℝ)) • layerIndicator n L i) ∧
      (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • ((colBlockZero n L A i) *ᵥ y) +
          ((1 - p) / (n : ℝ)) • layerIndicator n L i)^[k] y0)
        Filter.atTop (𝓝 li))) ∧
    (∀ l : Fin n × Fin L → ℝ,
      l = p • (A *ᵥ l) + ((1 - p) / (n : ℝ)) • allOnesVec n L →
      ∃! g : Fin n × Fin L → ℝ,
        (g = p • (((A + C) *ᵥ g) + (C *ᵥ l)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ l)) +
            ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L)^[k] y0)
          Filter.atTop (𝓝 g))) ∧
    (∀ (i : Fin L) (li : Fin n × Fin L → ℝ),
      li = p • ((colBlockZero n L A i) *ᵥ li) +
        ((1 - p) / (n : ℝ)) • layerIndicator n L i →
      ∃! gi : Fin n × Fin L → ℝ,
        (gi = p • (((A + C) *ᵥ gi) + (C *ᵥ li)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ li)) +
            ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i)^[k] y0)
          Filter.atTop (𝓝 gi))) ∧
    (∀ (i : Fin L) (Q : Finset (Fin n)), ∃! s : Fin n × Fin L → ℝ,
      (s = p • ((colBlockZero n L A i) *ᵥ s) +
        ((1 - p) / (n : ℝ)) • queryIndicator n L i Q) ∧
      (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
        (fun k : ℕ => (fun y => p • ((colBlockZero n L A i) *ᵥ y) +
          ((1 - p) / (n : ℝ)) • queryIndicator n L i Q)^[k] y0)
        Filter.atTop (𝓝 s))) ∧
    (∀ (i : Fin L) (Q : Finset (Fin n)) (s : Fin n × Fin L → ℝ),
      s = p • ((colBlockZero n L A i) *ᵥ s) +
        ((1 - p) / (n : ℝ)) • queryIndicator n L i Q →
      ∃! q : Fin n × Fin L → ℝ,
        (q = p • (((A + C) *ᵥ q) + (C *ᵥ s)) +
          ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i Q) ∧
        (∀ y0 : Fin n × Fin L → ℝ, Filter.Tendsto
          (fun k : ℕ => (fun y => p • (((A + C) *ᵥ y) + (C *ᵥ s)) +
            ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i Q)^[k] y0)
          Filter.atTop (𝓝 q)))

end WantedExt.Biology.MultilayerPageRankWanted
