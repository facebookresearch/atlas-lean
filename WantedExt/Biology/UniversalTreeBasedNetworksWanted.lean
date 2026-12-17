/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TreeOfBlobs
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import MathlibExt.Combinatorics.Enumerative.PlaneTreeAddress
public import Mathlib.Data.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Infinitely many universal binary tree-based networks -/

@[expose] public section

namespace WantedExt.Biology.UniversalTreeBasedNetworksWanted

open Domains.Biology.Phylogenetics.TreeOfBlobs
open MathlibExt.Biology.Phylogenetics.TreeCount

/-- A kept adjacency of `N`: an edge outside the linking arcs `I`, from `u` to `v`. -/
def keptEdge {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (I : Set E) (u v : V) : Prop :=
  ∃ e : E, e ∉ I ∧ N.src e = u ∧ N.tgt e = v

/-- Indegree of `v` counting only the edges outside the linking arcs `I`. -/
noncomputable def keptIndeg {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (I : Set E) (v : V) : ℕ :=
  Nat.card {e : E // e ∉ I ∧ N.tgt e = v}

/-- Outdegree of `v` counting only the edges outside the linking arcs `I`. -/
noncomputable def keptOutdeg {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (I : Set E) (v : V) : ℕ :=
  Nat.card {e : E // e ∉ I ∧ N.src e = v}

/-- `u` is a tree-child of `w`: the first vertex past the subdivision vertices on a kept ray
out of `w`, i.e. a kept neighbour followed by subdivision vertices only. -/
def treeChild {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (I : Set E) (w u : V) : Prop :=
  ∃ x, keptEdge N I w x ∧
    Relation.ReflTransGen (fun a b => keptEdge N I a b ∧ keptOutdeg N I a = 1) x u ∧
    keptOutdeg N I u ≠ 1

/-- `N` is tree-based with base tree `T`: for some set `I` of pairwise vertex-disjoint linking
arcs joining subdivision vertices, deleting `I` leaves a subdivision of (a planar drawing of)
`T`, witnessed by the embedding `ψ` of the drawing's addresses. -/
def TreeBasedWith {V E : Type*} [Finite V] [Finite E] (n : ℕ)
    (N : RootedBinaryNetwork (Fin n) V E)
    (T : RootedBinaryTree (Finset.univ : Finset (Fin n))) : Prop :=
  ∃ I : Set E, ∃ ψ : List Bool → V, ∃ t : PlaneTree.On (Finset.univ : Finset (Fin n)),
    ⟦t⟧ = T ∧
    (∀ e₁ e₂ : E, e₁ ∈ I → e₂ ∈ I → e₁ ≠ e₂ →
      N.src e₁ ≠ N.src e₂ ∧ N.src e₁ ≠ N.tgt e₂ ∧
        N.tgt e₁ ≠ N.src e₂ ∧ N.tgt e₁ ≠ N.tgt e₂) ∧
    (∀ e ∈ I, keptIndeg N I (N.src e) = 1 ∧ keptOutdeg N I (N.src e) = 1 ∧
      keptIndeg N I (N.tgt e) = 1 ∧ keptOutdeg N I (N.tgt e) = 1) ∧
    keptIndeg N I N.root = 0 ∧
    (∀ v, v ≠ N.root → keptIndeg N I v = 1) ∧
    (∀ v, Relation.ReflTransGen (keptEdge N I) N.root v) ∧
    (∀ v, keptOutdeg N I v = 0 ↔ v ∈ Set.range N.leaf) ∧
    (∀ p q, p ∈ t.1.nodes → q ∈ t.1.nodes → ψ p = ψ q → p = q) ∧
    ψ [] = N.root ∧
    (∀ p ∈ t.1.leafNodes, ∀ a, PlaneTree.subtreeAt t.1 p = some (PlaneTree.leaf a) →
      ψ p = N.leaf a) ∧
    (∀ p ∈ t.1.internalNodes, keptOutdeg N I (ψ p) = 2) ∧
    ∀ p ∈ t.1.internalNodes, ∀ u,
      treeChild N I (ψ p) u ↔ (u = ψ (p ++ [false]) ∨ u = ψ (p ++ [true]))

/-- `N` is universal: every rooted binary phylogenetic tree on the taxa is a base tree of it. -/
def Universal {V E : Type*} [Finite V] [Finite E] (n : ℕ)
    (N : RootedBinaryNetwork (Fin n) V E) : Prop :=
  ∀ T : RootedBinaryTree (Finset.univ : Finset (Fin n)), TreeBasedWith n N T

/-- **Infinitely many universal tree-based networks, parallel arcs allowed.** For every
`n > 1` there are infinitely many universal tree-based networks on a set of `n` leaves:
networks on the taxa `Fin n` of which every rooted binary phylogenetic tree is a base tree.
The networks here may have parallel arcs, which the networks of Hayamizu (2016), Definition 1.1,
do not, so this is a consequence of Hayamizu's Theorem 3.1, not that theorem itself. The trees
ranged over are the `(2 * n - 3)‼` rooted binary phylogenetic trees counted by
`MathlibExt.Biology.Phylogenetics.TreeCount.nat_card_rootedBinaryTree`. Networks are counted
as labelled networks, with vertices in `Fin a` and edges in `Fin b`. Theorem 3.1 answers in the
affirmative the question of Francis and Steel, who had exhibited a universal tree-based network
for `n = 3`.

Sources: M. Hayamizu, "On the existence of infinitely many universal tree-based networks",
Journal of Theoretical Biology 396 (2016), 204–206, https://doi.org/10.1016/j.jtbi.2016.02.023;
M. Hayamizu, arXiv:1512.02402 (2015), Section 2 (definitions), Proposition 2.2 and Theorem 3.1,
https://doi.org/10.48550/arXiv.1512.02402. -/
public theorem_wanted infinite_universal_treeBasedNetworks (n : ℕ) (hn : 1 < n) :
  Infinite {p : (Σ a b : ℕ, RootedBinaryNetwork (Fin n) (Fin a) (Fin b)) // Universal n p.2.2}

/-- **Infinitely many universal binary tree-based networks.** For every `n > 1` there are
infinitely many universal tree-based networks on a set of `n` leaves without parallel arcs:
networks on the taxa `Fin n`, no two of whose arcs have the same tail and the same head, of which
every rooted binary phylogenetic tree is a base tree. This is Theorem 3.1 of Hayamizu (2016) for
the networks of her Definition 1.1, read with no parallel arcs since the arcs of a graph `(V, A)`
there form a set `A`; `infinite_universal_treeBasedNetworks` drops that condition. The trees
ranged over are the `(2 * n - 3)‼` rooted binary phylogenetic trees counted by
`MathlibExt.Biology.Phylogenetics.TreeCount.nat_card_rootedBinaryTree`. Definition 1.1 also allows
a root of out-degree `1`, whereas a `RootedBinaryNetwork` has a root of out-degree `2`. The source
does not say that a universal network's root has out-degree `2`; it does, as the root of each of
its base trees has out-degree `2` and no linking arc meets the root. Networks are counted as
labelled networks, with vertices in `Fin a` and edges in `Fin b`. Theorem 3.1 answers in the
affirmative the question of Francis and Steel, who had exhibited a universal tree-based network
for `n = 3`.

Source: [M. Hayamizu, *On the existence of infinitely many universal tree-based networks*
(Definitions 1.1–1.3 and Theorem 3.1)][hayamizu2016universal]. -/
public theorem_wanted infinite_universal_treeBasedNetworks_noParallelArcs (n : ℕ) (hn : 1 < n) :
  Infinite {p : (Σ a b : ℕ, RootedBinaryNetwork (Fin n) (Fin a) (Fin b)) //
    (∀ e₁ e₂, p.2.2.src e₁ = p.2.2.src e₂ → p.2.2.tgt e₁ = p.2.2.tgt e₂ → e₁ = e₂) ∧
      Universal n p.2.2}

end WantedExt.Biology.UniversalTreeBasedNetworksWanted
