/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Logic.Relation

/-! # Correspondence between node-based and stem-based trees -/

@[expose] public section

namespace WantedExt.Biology.NodeStemCorrespondenceWanted

/-- A tree with edges directed from parent to child, with no ordering or restriction on children.
Every vertex is reachable from the root; the root has no parent and every other vertex has
exactly one parent. -/
structure RootedTree (V : Type*) where
  graph : Digraph V
  root : V
  no_parent : ∀ v, ¬ graph.Adj v root
  unique_parent : ∀ v, v ≠ root → ∃! p, graph.Adj p v
  reachable : ∀ v, Relation.ReflTransGen graph.Adj root v

/-- All vertices are labelled: `i : Fin n` represents the label `i.val + 1`. -/
abbrev NodeTree (n : ℕ) := RootedTree (Fin n)

/-- Canonical representatives of planted edge-labelled trees, up to label-preserving isomorphism.
The root is `none`; `some i` identifies the child of the edge labelled `i.val + 1`, rather than
a retained vertex label. Thus there are `n + 1` vertices, and each edge is indexed by its child. -/
structure StemTree (n : ℕ) extends RootedTree (Option (Fin n)) where
  root_eq : root = none
  planted : ∃! s : Fin n, graph.Adj none (some s)

/-- The label of an edge is the coordinate of its child. -/
def edgeLabel {n : ℕ} (U : StemTree n)
    (edge : {p : Option (Fin n) × Option (Fin n) // U.graph.Adj p.1 p.2}) : Fin n :=
  match h : edge.val.2 with
  | some v => v
  | none => (U.no_parent edge.val.1 (by simpa [U.root_eq, h] using edge.property)).elim

/-- Algorithm A adds the root and its stem, transfers each child label to its incoming edge,
and erases vertex labels, using the canonical coordinates of `StemTree`. -/
def AlgorithmA {n : ℕ} (T : NodeTree n) (U : StemTree n) : Prop :=
  (∀ v, U.graph.Adj none (some v) ↔ v = T.root) ∧
    (∀ v w, U.graph.Adj (some v) (some w) ↔ T.graph.Adj v w)

/-- Algorithm B labels children by their incoming edges, deletes the root and its unique edge,
and makes that edge's child the new root. -/
def AlgorithmB {n : ℕ} (U : StemTree n) (T : NodeTree n) : Prop :=
  U.graph.Adj none (some T.root) ∧
    (∀ v w, T.graph.Adj v w ↔ U.graph.Adj (some v) (some w))

/-- Vertex sets of general subtrees: a nonempty set with a top vertex from which every selected
vertex is reachable through selected vertices. Descendant closure is not required. -/
def IsNodeSubtree {n : ℕ} (T : NodeTree n) (S : Set (Fin n)) : Prop :=
  ∃ v ∈ S, ∀ w ∈ S,
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ T.graph.Adj a b) v w

/-- Edge-label sets of planted subtrees: a nonempty set with a distinguished stem edge from
which every selected edge is reachable through selected edges. In the canonical coordinates,
`U.graph.Adj (some a) (some b)` says that the edge labelled `b` follows the edge labelled `a`.
The selected edges and their endpoints form a connected subgraph, whose root is the stem's
parent and has only that stem as a selected child edge. Descendant closure is not required. -/
def IsPlantedSubtreeEdges {n : ℕ} (U : StemTree n) (S : Set (Fin n)) : Prop :=
  ∃ v ∈ S, ∀ w ∈ S,
    Relation.ReflTransGen
      (fun a b => a ∈ S ∧ b ∈ S ∧ U.graph.Adj (some a) (some b)) v w

/-- The vertex labels of the subtree containing an ancestor and all its descendants. -/
def nodeClade {n : ℕ} (T : NodeTree n) (v : Fin n) : Set (Fin n) :=
  {w | Relation.ReflTransGen T.graph.Adj v w}

/-- The edge labels of the planted subtree below the edge labelled `v`, including that stem.
Its vertices consist of the stem's parent together with the descendants of its child. -/
def stemClade {n : ℕ} (U : StemTree n) (v : Fin n) : Set (Fin n) :=
  {w | Relation.ReflTransGen U.graph.Adj (some v) (some w)}

/-- A monophyletic group in a node-based tree: an ancestor together with all its descendants. -/
def IsNodeClade {n : ℕ} (T : NodeTree n) (S : Set (Fin n)) : Prop :=
  ∃ v, S = nodeClade T v

/-- A stem-based clade uses a stem edge and includes every edge below it. -/
def IsStemClade {n : ℕ} (U : StemTree n) (S : Set (Fin n)) : Prop :=
  ∃ v, S = stemClade U v

/-- Edge labels in the subtree rooted at a vertex, excluding its incoming stem edge. -/
def vertexCladeEdges {n : ℕ} (U : StemTree n) (v : Option (Fin n)) : Set (Fin n) :=
  {w | Relation.TransGen U.graph.Adj v (some w)}

/-- Algorithms A and B are mutually inverse bijections between rooted trees with all `n`
vertices labelled `1, …, n` and planted trees with `n + 1` vertices and all `n` edges labelled
`1, …, n`. Nonemptiness is intrinsic to the stored root, so there are no such trees for `n = 0`.
Canonical representatives identify each non-root stem-tree vertex by its incoming edge label;
no vertex identities or planar ordering survive the erasure of labels.

The bijection permits arbitrary branching, including polytomies. Vertex sets of general
subtrees correspond exactly to edge sets of planted subtrees. Under the source's convention,
a proper subtree consists of a vertex and all its descendants; it may be the whole tree.
These correspond to proper planted subtrees containing a stem and all edges below it.
Consequently vertex-based and stem-based clades describe the same monophyletic groups when
applied to their respective tree types. A branching non-planted subtree gives a counterexample:
its edge labels need not even form a subtree in the corresponding node-based tree, and applying
a vertex-based clade definition to a stem-based tree can produce a non-monophyletic group.

Source: J. Martin, D. Blackburn and E. O. Wiley, "Are node-based and stem-based clades
equivalent? Insights from graph theory", PLoS Currents Tree of Life (2010), Algorithms A and B,
Theorem 1 and the discussion of monophyly, https://doi.org/10.1371/currents.RRN1196. -/
public theorem_wanted nodeStemCorrespondence :
    (∀ n : ℕ, ∃ e : NodeTree n ≃ StemTree n,
      (∀ T, AlgorithmA T (e T)) ∧
      (∀ U, AlgorithmB U (e.symm U)) ∧
      (∀ U : StemTree n, Function.Bijective (edgeLabel U)) ∧
      (∀ T S, IsNodeSubtree T S ↔ IsPlantedSubtreeEdges (e T) S) ∧
      (∀ T v, nodeClade T v = stemClade (e T) v) ∧
      (∀ T S, IsNodeClade T S ↔ IsStemClade (e T) S)) ∧
    (∃ T : NodeTree 3, ∃ U : StemTree 3, AlgorithmA T U ∧
      ∃ v a b : Fin 3, a ≠ b ∧
        U.graph.Adj (some v) (some a) ∧ U.graph.Adj (some v) (some b) ∧
        ¬ IsNodeSubtree T (vertexCladeEdges U (some v)) ∧
        ¬ IsNodeClade T (vertexCladeEdges U (some v)))

end WantedExt.Biology.NodeStemCorrespondenceWanted
