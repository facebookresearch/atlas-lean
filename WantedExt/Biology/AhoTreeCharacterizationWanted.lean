/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # The Aho tree characterizes best match graphs -/

@[expose] public section

namespace WantedExt.Biology.AhoTreeCharacterizationWanted

open Cslib.Bioinformatics.Phylogenetics.Splits

/-- The cluster below the last common ancestor, obtained by intersecting all clusters
containing both leaves. In a hierarchy on all leaves, this is its smallest such cluster. -/
noncomputable def lcaCluster {α : Type*} [Fintype α] [DecidableEq α]
    (H : Finset (Finset α)) (x y : α) : Finset α := by
  classical
  exact Finset.univ.filter fun z => ∀ C ∈ H, x ∈ C → y ∈ C → z ∈ C

/-- The directed best match graph. Cluster inclusion orders ancestors from below to above,
so a best match minimizes the last common ancestor among leaves of the target colour. -/
noncomputable def bestMatchGraph {α : Type*} [Fintype α] [DecidableEq α]
    {S : Type*} (H : Finset (Finset α)) (σ : α → S) : Digraph α where
  Adj x y := σ x ≠ σ y ∧
    ∀ y', σ y' = σ y → lcaCluster H x y ⊆ lcaCluster H x y'

/-- A rooted phylogenetic tree, represented by its clusters, explains the coloured digraph.
Cluster systems allow multifurcations and identify topologies up to labelled isomorphism. -/
def Explains {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}
    (H : Finset (Finset α)) (G : Digraph α) (σ : α → S) : Prop :=
  IsHierarchy Finset.univ H ∧ bestMatchGraph H σ = G

/-- The coloured digraph is explained by some rooted phylogenetic tree. -/
def IsBestMatchGraph {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}
    (G : Digraph α) (σ : α → S) : Prop :=
  ∃ H : Finset (Finset α), Explains H G σ

/-- Informative triples `ab | b'`: distinct leaves, equal target colours different from
`a`'s colour, an arc to `b`, and no arc to `b'`. -/
def informativeTriples {α : Type*} {S : Type*} (G : Digraph α) (σ : α → S) :
    Set (Triplet α) :=
  {t | t.x ≠ t.y ∧ t.x ≠ t.z ∧ t.y ≠ t.z ∧
    σ t.x ≠ σ t.y ∧ σ t.y = σ t.z ∧ G.Adj t.x t.y ∧ ¬ G.Adj t.x t.z}

/-- The undirected Aho graph on the current leaf subset: join the closer pair of each
triple whose three leaves lie in that subset. Vertices outside it are isolated. -/
def ahoGraph {α : Type*} [DecidableEq α] (R : Set (Triplet α)) (C : Finset α) :
    SimpleGraph α :=
  SimpleGraph.fromRel fun x y =>
    x ∈ C ∧ y ∈ C ∧ ∃ t ∈ R, t.x = x ∧ t.y = y ∧ t.z ∈ C

/-- All connected components of the restricted Aho graph, with duplicates removed. -/
noncomputable def ahoComponents {α : Type*} [DecidableEq α]
    (R : Set (Triplet α)) (C : Finset α) : Finset (Finset α) := by
  classical
  exact C.image fun x => C.filter fun y => (ahoGraph R C).Reachable x y

/-- BUILD with a recursion budget. A singleton returns a leaf; a larger subset must split
into at least two connected components, and every recursive call must succeed. -/
noncomputable def build {α : Type*} [DecidableEq α] :
    ℕ → Set (Triplet α) → Finset α → Option (Finset (Finset α))
  | 0, _, _ => none
  | k + 1, R, C => by
      classical
      exact if C.Nonempty then
        if C.card = 1 then some {C}
        else
          let parts := ahoComponents R C
          if 1 < parts.card ∧ ∀ D ∈ parts, (build k R D).isSome then
            some (insert C (parts.biUnion fun D => (build k R D).getD ∅))
          else none
      else none

/-- The canonical, possibly multifurcating Aho tree, or failure. The leaf count bounds
recursion because every successful split strictly decreases the size of each part. -/
noncomputable def ahoTree {α : Type*} [Fintype α] [DecidableEq α]
    (R : Set (Triplet α)) : Option (Finset (Finset α)) :=
  build (Fintype.card α) R Finset.univ

/-- An explaining tree is least resolved when contracting any inner edge changes its
best match graph. Contraction deletes exactly one non-root, non-singleton cluster. -/
def LeastResolved {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}
    (H : Finset (Finset α)) (G : Digraph α) (σ : α → S) : Prop :=
  Explains H G σ ∧ ∀ C ∈ H, 1 < C.card → C ≠ Finset.univ →
    bestMatchGraph (H.erase C) σ ≠ G

/-- A finite nonempty vertex-coloured digraph with exactly `n` used colours is an
`n`-coloured best match graph if and only if BUILD succeeds on its informative triples
and the resulting Aho tree explains exactly that digraph. Moreover, for a best match
graph, this Aho tree is its unique least resolved explaining tree, up to root- and
leaf-label-preserving isomorphism (equality of cluster systems here). No connectedness
assumption is imposed. Finiteness, nonemptiness and surjective colouring make explicit
the finite leaf-coloured phylogenetic-tree setting of the source.

Source: D. Schaller et al., "Corrigendum to 'Best match graphs'", Journal of Mathematical
Biology 82 (2021), 47, Definition 1, Corollary 1, Theorem 1 and corrected Algorithm 1,
https://doi.org/10.1007/s00285-021-01601-6. See also M. Geiß et al., "Best match graphs",
Journal of Mathematical Biology 78 (2019), 2015–2057,
https://doi.org/10.1007/s00285-019-01332-9. -/
public theorem_wanted isBestMatchGraph_iff_ahoTree_explains
    (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (n : ℕ) (G : Digraph α) (σ : α → Fin n) (hσ : Function.Surjective σ) :
    (IsBestMatchGraph G σ ↔
      ∃ H : Finset (Finset α),
        ahoTree (informativeTriples G σ) = some H ∧ Explains H G σ) ∧
    (IsBestMatchGraph G σ →
      ∃ H : Finset (Finset α), ahoTree (informativeTriples G σ) = some H ∧
        LeastResolved H G σ ∧
        ∀ H' : Finset (Finset α), LeastResolved H' G σ → H' = H)

end WantedExt.Biology.AhoTreeCharacterizationWanted
