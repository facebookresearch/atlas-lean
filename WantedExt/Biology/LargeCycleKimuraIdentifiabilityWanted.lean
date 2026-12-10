/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.CoordinateProjectionMatroidIdentifiability
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace WantedExt.Biology.LargeCycleKimuraIdentifiabilityWanted

open scoped BigOperators

abbrev State := ZMod 2 × ZMod 2

inductive KimuraModel
  | k2p
  | k3p
  deriving DecidableEq

structure LargeCycleNetwork (n v : ℕ) where
  graph : SimpleGraph (Fin v)
  leaf : Fin n ↪ Fin v
  leaf_degree : ∀ i, Nat.card {w // graph.Adj (leaf i) w} = 1
  internal_degree : ∀ a, a ∉ Set.range leaf → Nat.card {w // graph.Adj a w} = 3
  connected : graph.Connected
  cycle_base : Fin v
  cycle : graph.Walk cycle_base cycle_base
  isCycle : cycle.IsCycle
  large_cycle : 4 ≤ cycle.length
  unique_cycle : ∀ (a : Fin v) (p : graph.Walk a a),
    p.IsCycle → p.edgeSet = cycle.edgeSet
  reticulation : Fin v
  incoming : Fin 2 ↪ Fin v
  incoming_cycle : ∀ i, s(incoming i, reticulation) ∈ cycle.edges

def Isomorphic {n v₁ v₂ : ℕ} (N₁ : LargeCycleNetwork n v₁)
    (N₂ : LargeCycleNetwork n v₂) : Prop :=
  ∃ f : Fin v₁ ≃ Fin v₂,
    (∀ a b, N₁.graph.Adj a b ↔ N₂.graph.Adj (f a) (f b)) ∧
    (∀ i, f (N₁.leaf i) = N₂.leaf i) ∧ f N₁.reticulation = N₂.reticulation

structure Parameters {n v : ℕ} (model : KimuraModel) (N : LargeCycleNetwork n v) where
  edge : Fin v → Fin v → State → ℝ
  edge_symm : ∀ a b, edge a b = edge b a
  edge_nonneg : ∀ a b, N.graph.Adj a b → ∀ g, 0 ≤ edge a b g
  edge_sum : ∀ a b, N.graph.Adj a b → ∑ g, edge a b g = 1
  k2p_constraint : model = .k2p → ∀ a b, N.graph.Adj a b →
    edge a b (1, 0) = edge a b (1, 1)
  mixing : ℝ
  mixing_nonneg : 0 ≤ mixing
  mixing_le_one : mixing ≤ 1

noncomputable def treeDistribution {n v : ℕ} {model : KimuraModel}
    (N : LargeCycleNetwork n v) (θ : Parameters model N) (deleted : Fin 2)
    (x : Fin n → State) : ℝ := by
  classical
  exact ∑ σ : Fin v → State,
    if ∀ i, σ (N.leaf i) = x i then
      (1 / 4) * ∏ a : Fin v, ∏ b : Fin v,
        if a < b ∧ N.graph.Adj a b ∧
            s(a, b) ≠ s(N.incoming deleted, N.reticulation) then
          θ.edge a b (σ b - σ a)
        else 1
    else 0

noncomputable def networkDistribution {n v : ℕ} {model : KimuraModel}
    (N : LargeCycleNetwork n v) (θ : Parameters model N) (x : Fin n → State) : ℝ :=
  θ.mixing * treeDistribution N θ 0 x +
    (1 - θ.mixing) * treeDistribution N θ 1 x

noncomputable def networkVariety {n v : ℕ} (model : KimuraModel)
    (N : LargeCycleNetwork n v) : Set ((Fin n → State) → ℂ) :=
  MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ
    (Set.range fun θ : Parameters model N =>
      fun x : Fin n → State => (networkDistribution N θ x : ℂ)))

noncomputable def complexDimension {ι : Type*} (V : Set (ι → ℂ)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial ι ℂ ⧸ MvPolynomial.vanishingIdeal ℂ V)

/-- **Generic identifiability of large-cycle K2P and K3P network models.**
For either Kimura model, any two non-isomorphic semi-directed networks on the same `n`
labelled leaves, with one cycle of length at least four and binary trees attached to its
vertices, satisfy `dim (V₁ ∩ V₂) < min (dim V₁) (dim V₂)`.

A semi-directed network is represented by a finite connected simple graph with labelled
vertices of degree one, all other vertices of degree three, a unique cycle of length at
least four, and a distinguished reticulation whose two incoming edges lie on that cycle.
Isomorphisms preserve leaf labels and the reticulation; auxiliary cycle walks, incoming-edge
orderings and vertex names are not part of the identifiable parameter.

The states are `ZMod 2 × ZMod 2`, the root distribution is uniform, and an edge transition
from `g` to `h` has probability `θ.edge a b (h - g)`. Edge probabilities are nonnegative
and sum to one. K2P equates the two transversion probabilities at `(1, 0)` and `(1, 1)`;
K3P imposes no additional equality. The two displayed trees delete the two incoming
reticulation edges and inherit a single assignment of edge parameters, including shared
edges. Their distributions are mixed with a weight in `[0, 1]`.

`networkVariety` is the complex Zariski closure of this stochastic image, and dimension
is the Krull dimension of its complex coordinate ring; the empty intersection has
dimension `⊥`. This retains the source's complex convention, whereas the imported
coordinate-projection certificate uses real coordinate rings.

Source: B. Hollering and S. Sullivant, "Identifiability in phylogenetics using algebraic
matroids" (2019), Section 5, Definitions 5.1, 5.2, 5.5, 5.6 and Corollary 5.10,
https://doi.org/10.48550/arXiv.1909.13754. -/
public theorem_wanted generic_identifiability_large_cycle {n v₁ v₂ : ℕ}
    (model : KimuraModel) (N₁ : LargeCycleNetwork n v₁) (N₂ : LargeCycleNetwork n v₂)
    (h_distinct : ¬ Isomorphic N₁ N₂) :
    complexDimension (networkVariety model N₁ ∩ networkVariety model N₂) <
      min (complexDimension (networkVariety model N₁))
        (complexDimension (networkVariety model N₂))

end WantedExt.Biology.LargeCycleKimuraIdentifiabilityWanted
