/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Digraph.PathsBetween

/-! # Tree-child phylogenetic networks -/

@[expose] public section

namespace WantedExt.Biology.TreeChildNetworksWanted

/-- The number of distinct children of a vertex. -/
def outDegree {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (v : V) : ℕ :=
  ({w | G.Adj v w} : Finset V).card

/-- A tree vertex has one parent and two children. -/
def IsTreeVertex {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (v : V) : Prop :=
  (G.parentsOf v).card = 1 ∧ outDegree G v = 2

/-- A reticulation has two parents and one child. -/
def IsReticulation {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (v : V) : Prop :=
  (G.parentsOf v).card = 2 ∧ outDegree G v = 1

/-- A finite rooted binary phylogenetic network with bijective taxon labels on its leaves.
For one taxon all vertices coincide with the root, which is also the labelled leaf.
For at least two taxa the root has degrees `0/2`, leaves have degrees `1/0`, and other
vertices have degrees `1/2` or `2/1`. Adjacency is a relation, so parallel arcs are absent.
This includes the singleton case excluded by the multigraph model in `TreeOfBlobs`. -/
def IsRootedBinaryNetwork {X V : Type*} [Fintype X] [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (root : V) (leaf : X → V) : Prop :=
  G.IsAcyclic ∧
    (∀ v, Relation.ReflTransGen G.Adj root v) ∧
    Function.Injective leaf ∧
    (∀ v, v ∈ G.leaves ↔ ∃ x, leaf x = v) ∧
    (G.parentsOf root).card = 0 ∧
    (Fintype.card X = 1 → ∀ v, v = root) ∧
    (2 ≤ Fintype.card X →
      outDegree G root = 2 ∧
        (∀ v, v ∈ G.leaves → (G.parentsOf v).card = 1) ∧
        (∀ v, v ≠ root → v ∉ G.leaves → IsTreeVertex G v ∨ IsReticulation G v))

/-- Every non-leaf vertex has a child that is a tree vertex or a leaf. -/
def TreeChild {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, v ∉ G.leaves → ∃ w, G.Adj v w ∧ (IsTreeVertex G w ∨ w ∈ G.leaves)

/-- Every vertex reaches a leaf along a path whose intermediate vertices are tree vertices.
Singleton paths are allowed, and neither endpoint is required to be a tree vertex. -/
def TreePathProperty {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, ∃ x, x ∈ G.leaves ∧ ∃ p ∈ G.pathsBetween v x,
    ∀ w ∈ p, w ≠ v → w ≠ x → IsTreeVertex G w

/-- No tree vertex has two distinct reticulation children, and no reticulation has
a reticulation child. -/
def AvoidsReticulationConfigurations {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] : Prop :=
  (∀ v a b, IsTreeVertex G v → G.Adj v a → G.Adj v b → a ≠ b →
    ¬ (IsReticulation G a ∧ IsReticulation G b)) ∧
    (∀ v w, IsReticulation G v → G.Adj v w → ¬ IsReticulation G w)

/-- Some leaf has this vertex on every directed path from the root to that leaf. -/
def Visible {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (root v : V) : Prop :=
  ∃ x, x ∈ G.leaves ∧ ∀ p ∈ G.pathsBetween root x, v ∈ p

/-- For a rooted binary phylogenetic network on a nonempty finite taxon set with finitely
many vertices and no parallel arcs, tree-childness is equivalent to the tree-path property
and to avoiding two reticulation children at a tree vertex and a reticulation child at a
reticulation. Moreover, every vertex of a tree-child network is visible: for each vertex
there exists a leaf such that every root-to-that-leaf path contains the vertex.

The singleton network is included. Paths may start at a leaf and have length zero; only
intermediate vertices in the tree-path property must be tree vertices. The root is not a
tree vertex under the degree `1/2` convention. Finiteness of the vertex set is explicit,
as required for the terminating-path argument. The decidable adjacency instance only
allows the existing finite graph APIs to be used.

Sources: S. Kong, J. C. Pons, L. Kubatko and K. Wicke, "Classes of explicit phylogenetic
networks and their biological and mathematical significance", Journal of Mathematical
Biology 84 (2022), 47, Definition 1 (Section 2) and Section 3.1, "Tree-child networks",
https://doi.org/10.1007/s00285-022-01746-y; G. Cardona, F. Rosselló and G. Valiente,
"Comparison of tree-child phylogenetic networks", IEEE/ACM Transactions on Computational
Biology and Bioinformatics 6 (2009), 552–569, https://doi.org/10.1109/TCBB.2007.70270. -/
public theorem_wanted treeChild_characterizations_and_visibility
    {X V : Type*} [Fintype X] [Nonempty X] [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (root : V) (leaf : X → V)
    (hN : IsRootedBinaryNetwork G root leaf) :
    (TreeChild G ↔ TreePathProperty G) ∧
      (TreeChild G ↔ AvoidsReticulationConfigurations G) ∧
      (TreeChild G → ∀ v, Visible G root v)

end WantedExt.Biology.TreeChildNetworksWanted
