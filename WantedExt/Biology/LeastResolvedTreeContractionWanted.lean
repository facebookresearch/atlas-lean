/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Basic
public import MathlibExt.Combinatorics.Digraph.FiniteDAG

/-! # Edge contraction preserves least resolved trees of best match graphs -/

@[expose] public section

namespace WantedExt.Biology.LeastResolvedTreeContractionWanted

/-- The ancestor relation of a digraph: `treeAnc G u v` holds when `u` is an ancestor-or-self
of `v`, i.e. `v` is reachable from `u` by a directed walk. In the paper's notation this is
`v ≼_T u`. -/
abbrev treeAnc {V : Type*} (G : Digraph V) : V → V → Prop :=
  Relation.ReflTransGen G.Adj

/-- `IsLCA Anc w x y`: `w` is a last common ancestor of `x` and `y` for the ancestor
relation `Anc`: a common ancestor-or-self lying below-or-equal every other common
ancestor-or-self (the paper's `≼_T`-minimal common ancestor). -/
def IsLCA {V : Type*} (Anc : V → V → Prop) (w x y : V) : Prop :=
  Anc w x ∧ Anc w y ∧ ∀ z, Anc z x → Anc z y → Anc z w

/-- `IsInnerEdge G e`: `e = (u, v)` is an inner edge of `G`: an arc joining two inner
(non-leaf) vertices. Contracting inner edges preserves the leaf set. -/
def IsInnerEdge {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (e : V × V) : Prop :=
  G.Adj e.1 e.2 ∧ e.1 ∉ G.leaves ∧ e.2 ∉ G.leaves

/-- `Phylogenetic G`: every inner (non-leaf) vertex of `G` has at least two children.
All trees in the source are assumed phylogenetic. -/
def Phylogenetic {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, v ∉ G.leaves → ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b

/-- The ancestor relation of the tree `T_A` obtained by contracting the edge set `A`,
pulled back to the vertex type of `T`: `x` is an ancestor-or-self of `y` after contraction
when some `A`-identified representatives are so related in `T`. For sets of inner edges
this represents the ancestor order of `T_A`, whose leaves are identified with those of `T`. -/
def ContrAnc {V : Type*} (G : Digraph V) (A : Set (V × V)) : V → V → Prop :=
  fun x y =>
    ∃ x' y', Relation.EqvGen (fun a b => (a, b) ∈ A) x x' ∧
      Relation.EqvGen (fun a b => (a, b) ∈ A) y y' ∧
      Relation.ReflTransGen G.Adj x' y'

/-- `IsBestMatch G Anc σ x y`: the leaf `y` is a best match of the leaf `x` for the
ancestor relation `Anc`: `σ y ≠ σ x`, and the last common ancestor of `x` and `y` lies
below-or-equal that of `x` and `y'` for every leaf `y'` of the same color as `y`. The last
common ancestors are witnessed existentially, which is equivalent to the source's
formulation since they exist uniquely in a rooted tree. -/
def IsBestMatch {V : Type*} {Color : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (Anc : V → V → Prop) (σ : { v // v ∈ G.leaves } → Color)
    (x y : { v // v ∈ G.leaves }) : Prop :=
  σ y ≠ σ x ∧
    ∀ y' : { v // v ∈ G.leaves }, σ y' = σ y →
      ∃ w w', IsLCA Anc w x.1 y.1 ∧ IsLCA Anc w' x.1 y'.1 ∧ Anc w' w

/-- The arc set of the best match graph for the ancestor relation `Anc`: pairs of leaves
`(x, y)` with `y` a best match of `x`. With `Anc = treeAnc G` this is `G(T, σ)`; with
`Anc = ContrAnc G A` it is `G(T_A, σ)` on the common leaf set. -/
def bmgArcSet {V : Type*} {Color : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (Anc : V → V → Prop) (σ : { v // v ∈ G.leaves } → Color) :
    Set ({ v // v ∈ G.leaves } × { v // v ∈ G.leaves }) :=
  { p | IsBestMatch G Anc σ p.1 p.2 }

/-- `IsLeastResolved G σ`: no nonempty set of inner edges of `G` contracts without changing
the best match graph. The source quantifies over all edge subsets; contracting a pendant
edge alters the leaf set and hence the graph, so only inner-edge subsets constrain. -/
def IsLeastResolved {V : Type*} {Color : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (σ : { v // v ∈ G.leaves } → Color) : Prop :=
  ∀ B : Set (V × V), B ⊆ { e | IsInnerEdge G e } → B.Nonempty →
    bmgArcSet G (ContrAnc G B) σ ≠ bmgArcSet G (treeAnc G) σ

/-- `IsLeastResolvedAfter G A σ`: the contracted tree `(T_A, σ)` is least resolved. The
edges of `T_A` are identified with the uncontracted edges `E(T) ∖ A`, and contracting `B`
in `T_A` with contracting `A ∪ B` in `T`. -/
def IsLeastResolvedAfter {V : Type*} {Color : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (A : Set (V × V)) (σ : { v // v ∈ G.leaves } → Color) : Prop :=
  ∀ B : Set (V × V), B ⊆ { e | IsInnerEdge G e } \ A → B.Nonempty →
    bmgArcSet G (ContrAnc G (A ∪ B)) σ ≠ bmgArcSet G (ContrAnc G A) σ

/-- **Edge contraction preserves least resolved trees of best match graphs.** Let `(T, σ)`
be a least resolved leaf-colored phylogenetic tree and `A` a set of inner edges of `T`.
Then the contracted tree `(T_A, σ)` is again least resolved; if `A` is nonempty the
contraction strictly enlarges the best match graph; and distinct inner edges give distinct
best match graphs. The vertex type is finite (tacit in the source) and the color set is
nonempty (the source's standing condition on the color set `S`).

Source: D. Schaller, M. Geiß, M. Hellmuth, P. F. Stadler, "Arc-completion of 2-colored
best match graphs to binary-explainable best match graphs", arXiv:2103.06665 (2021),
Propositions 1 and 2, Theorem 1, Corollaries 1 and 2,
https://doi.org/10.48550/arXiv.2103.06665. -/
public theorem_wanted contraction_preserves_leastResolved
    {V : Type*} {Color : Type*} [Fintype V] [Nonempty Color]
    (G : Digraph V) [DecidableRel G.Adj] (r : V)
    (hTree : G.IsRootedTree r) (hPhylo : Phylogenetic G)
    (σ : { v // v ∈ G.leaves } → Color)
    (hLRT : IsLeastResolved G σ)
    (A : Set (V × V)) (hA : ∀ e ∈ A, IsInnerEdge G e) :
    (IsLeastResolvedAfter G A σ) ∧
      (A.Nonempty →
        bmgArcSet G (treeAnc G) σ ⊂ bmgArcSet G (ContrAnc G A) σ) ∧
      (∀ e e' : V × V, IsInnerEdge G e → IsInnerEdge G e' → e ≠ e' →
        bmgArcSet G (ContrAnc G {e}) σ ≠ bmgArcSet G (ContrAnc G {e'}) σ)

end WantedExt.Biology.LeastResolvedTreeContractionWanted
