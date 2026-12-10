/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Orchard networks and cherry picking -/

@[expose] public section

namespace WantedExt.Biology.OrchardNetworksWanted

/-- Raw data for a phylogenetic network: a finite set `vertices` of vertices drawn from an ambient
type `V`, a directed graph `graph` on `V` whose arcs run from parent to child (arcs form a relation,
so there are no parallel arcs), a distinguished vertex `root`, a finite set `taxa` of taxa in `X`,
and a partial labelling `label : V → Option X`. No condition relates these fields; `IsNetwork` says
when they form a phylogenetic network. -/
structure NetworkData (V X : Type*) where
  vertices : Finset V
  graph : Digraph V
  root : V
  taxa : Finset X
  label : V → Option X

noncomputable def indegree {V X : Type*} [Fintype V] (N : NetworkData V X)
    (v : V) : ℕ := by
  classical
  exact (N.graph.parentsOf v).card

noncomputable def outdegree {V X : Type*} [Fintype V] (N : NetworkData V X)
    (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (N.graph.Adj v)).card

def IsTreeNode {V X : Type*} [Fintype V] (N : NetworkData V X) (v : V) : Prop :=
  v ∈ N.vertices ∧ indegree N v = 1 ∧ 2 ≤ outdegree N v

def IsReticulation {V X : Type*} [Fintype V] (N : NetworkData V X) (v : V) : Prop :=
  v ∈ N.vertices ∧ 2 ≤ indegree N v ∧ outdegree N v = 1

def IsLeaf {V X : Type*} [Fintype V] (N : NetworkData V X) (v : V) : Prop :=
  v ∈ N.vertices ∧ indegree N v = 1 ∧ outdegree N v = 0

/-- `N` is a phylogenetic network on the taxa `N.taxa` (van Iersel, Janssen, Jones and Murakami
2022, Definition 1): its graph is acyclic and every arc joins two vertices of `N.vertices`; `N.root`
is a vertex with indegree 0 and outdegree 1; every other vertex is a tree node (indegree 1,
outdegree at least 2), a reticulation (indegree at least 2, outdegree 1) or a leaf (indegree 1,
outdegree 0); exactly the leaves carry a label, every label lies in `N.taxa`, and each taxon labels
exactly one vertex, so `label` is a bijection between the leaves and `N.taxa`. Degrees are counted
in the graph on the finite type `V`, which has no parallel arcs. -/
def IsNetwork {V X : Type*} [Fintype V] (N : NetworkData V X) : Prop :=
  N.graph.IsAcyclic ∧
  (∀ u v, N.graph.Adj u v → u ∈ N.vertices ∧ v ∈ N.vertices) ∧
  N.root ∈ N.vertices ∧ indegree N N.root = 0 ∧ outdegree N N.root = 1 ∧
  (∀ v ∈ N.vertices, v ≠ N.root →
    IsTreeNode N v ∨ IsReticulation N v ∨ IsLeaf N v) ∧
  (∀ v, (∃ a, N.label v = some a) ↔ IsLeaf N v) ∧
  (∀ v a, N.label v = some a → a ∈ N.taxa) ∧
  (∀ a, a ∈ N.taxa ↔ ∃! v, N.label v = some a)

def IsBinary {V X : Type*} [Fintype V] (N : NetworkData V X) : Prop :=
  IsNetwork N ∧ ∀ v, IsTreeNode N v ∨ IsReticulation N v →
    indegree N v + outdegree N v = 3

/-- The number of arcs entering reticulations, minus the number of reticulations. -/
noncomputable def reticulationNumber {V X : Type*} [Fintype V]
    (N : NetworkData V X) : ℕ := by
  classical
  let R := N.vertices.filter (IsReticulation N)
  exact (∑ v ∈ R, indegree N v) - R.card

def IsCherry {V X : Type*} [Fintype V] (N : NetworkData V X) (x y : V) : Prop :=
  x ≠ y ∧ IsLeaf N x ∧ IsLeaf N y ∧ ∃ p, N.graph.Adj p x ∧ N.graph.Adj p y

def IsReticulatedCherry {V X : Type*} [Fintype V] (N : NetworkData V X)
    (x y : V) : Prop :=
  x ≠ y ∧ IsLeaf N x ∧ IsLeaf N y ∧ ∃ px py,
    IsReticulation N px ∧ N.graph.Adj px x ∧ N.graph.Adj py y ∧ N.graph.Adj py px

def IsReduciblePair {V X : Type*} [Fintype V] (N : NetworkData V X)
    (x y : V) : Prop :=
  IsCherry N x y ∨ IsReticulatedCherry N x y

noncomputable def deleteLeaf {V X : Type*} (N : NetworkData V X)
    (x : V) : NetworkData V X := by
  classical
  exact { N with
    vertices := N.vertices.erase x
    graph := ⟨fun u v => u ≠ x ∧ v ≠ x ∧ N.graph.Adj u v⟩
    taxa := N.taxa.filter (fun a => N.label x ≠ some a)
    label := fun v => if v = x then none else N.label v }

def deleteArc {V X : Type*} (N : NetworkData V X) (p q : V) : NetworkData V X :=
  { N with graph := ⟨fun u v => N.graph.Adj u v ∧ ¬ (u = p ∧ v = q)⟩ }

/-- Remove `v` and splice its parent `p` to its child `c`. -/
noncomputable def suppress {V X : Type*} (N : NetworkData V X)
    (v p c : V) : NetworkData V X := by
  classical
  exact { N with
    vertices := N.vertices.erase v
    graph := ⟨fun u w => u ≠ v ∧ w ≠ v ∧
      (N.graph.Adj u w ∨ (u = p ∧ w = c))⟩ }

def SuppressionStep {V X : Type*} [Fintype V]
    (N M : NetworkData V X) : Prop :=
  ∃ v p c, v ∈ N.vertices ∧ indegree N v = 1 ∧ outdegree N v = 1 ∧
    N.graph.Adj p v ∧ N.graph.Adj v c ∧ N.label v = none ∧ M = suppress N v p c

def IsSuppressed {V X : Type*} [Fintype V] (N : NetworkData V X) : Prop :=
  ∀ v ∈ N.vertices, ¬ (indegree N v = 1 ∧ outdegree N v = 1)

/-- `M` is obtained from `N` by reducing (picking) the ordered pair of leaves `(x, y)` (van Iersel,
Janssen, Jones and Murakami 2022, Definition 3). If `(x, y)` is a cherry (distinct leaves with a
common parent), delete the leaf `x` with its arcs, its label and its taxon; if `(x, y)` is a
reticulated cherry (distinct leaves such that the parent `p_x` of `x` is a reticulation and `p_x`
and `y` have a common parent `p_y`), delete the arc from `p_y` to `p_x`. Then suppress unlabelled
vertices of indegree 1 and outdegree 1 one at a time (delete the vertex and add an arc from its
parent to its child) until no vertex of `M` has indegree 1 and outdegree 1. -/
def Reduces {V X : Type*} [Fintype V] (N : NetworkData V X)
    (x y : V) (M : NetworkData V X) : Prop :=
  ∃ K : NetworkData V X,
    ((IsCherry N x y ∧ K = deleteLeaf N x) ∨
      (IsReticulatedCherry N x y ∧ ∃ px py,
        IsReticulation N px ∧ N.graph.Adj px x ∧ N.graph.Adj py y ∧
        N.graph.Adj py px ∧ K = deleteArc N py px)) ∧
    Relation.ReflTransGen SuppressionStep K M ∧ IsSuppressed M

def NetworkReductionStep {V X : Type*} [Fintype V]
    (N M : NetworkData V X) : Prop :=
  IsNetwork N ∧ IsNetwork M ∧ ∃ x y, Reduces N x y M

/-- The planted single-leaf tree consists of its root and one labelled leaf. -/
def IsSingleLeafTree {V X : Type*} [Fintype V] (N : NetworkData V X) : Prop := by
  classical
  exact IsNetwork N ∧ ∃ l, l ≠ N.root ∧ N.vertices = {N.root, l} ∧
    ∀ u v, N.graph.Adj u v ↔ u = N.root ∧ v = l

def IsOrchard {V X : Type*} [Fintype V] (N : NetworkData V X) : Prop :=
  IsNetwork N ∧ ∃ T : NetworkData V X,
    Relation.ReflTransGen NetworkReductionStep N T ∧ IsSingleLeafTree T

/-- Every reduction of a reducible ordered leaf pair in a finite orchard phylogenetic network
produces an orchard network on a subset of the original taxa. Thus orchard membership is
preserved regardless of which reducible pair is chosen, without requiring identical reduction
sequences. Networks may be nonbinary. We use simple directed graphs, with a planted root and
the two-vertex planted single-leaf tree as the terminal network.

Source: L. van Iersel, R. Janssen, M. Jones and Y. Murakami, "Orchard networks are trees with
additional horizontal arcs", Bulletin of Mathematical Biology 84 (2022), Section 2,
Definitions 1–4 and the order-independence result quoted there,
https://doi.org/10.1007/s11538-022-01037-z. -/
public theorem_wanted orchard_of_reduces {V X : Type*} [Fintype V]
    (N : NetworkData V X) (hN : IsOrchard N) (x y : V)
    (hxy : IsReduciblePair N x y) (M : NetworkData V X) (hM : Reduces N x y M) :
    IsOrchard M ∧ M.taxa ⊆ N.taxa

end WantedExt.Biology.OrchardNetworksWanted
