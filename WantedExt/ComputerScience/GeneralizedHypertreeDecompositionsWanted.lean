/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.SafeConjunctiveQueries
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Generalized hypertree decompositions and generalized hypertreewidth

A generalized hypertree decomposition of a finite hypergraph is a tree decomposition whose bags
are each covered by a finite set of hyperedges. Its width is the largest number of hyperedges used
at a node, and generalized hypertreewidth is the least such width. Unlike an ordinary hypertree
decomposition, a generalized hypertree decomposition has no rooted "special condition".

For conjunctive queries, the vertices are the variables and each body atom contributes the set of
variables occurring in that atom. Constants do not contribute vertices, repeated variables count
once, and atoms with the same variable set give the same hyperedge because Mathlib hypergraphs have
sets of hyperedges. A query with no variables therefore has generalized hypertreewidth zero.

## References

* M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*,
  preliminary version of 19 August 2022, Definitions 18.1, 22.1 and 22.2, pp. 152, 183–184,
  <https://github.com/pdm-book/community>.
* G. Gottlob, Z. Miklós and T. Schwentick, "Generalized hypertree decompositions: NP-hardness and
  tractable variants", *Journal of the ACM* 56 (2009), no. 6, 1–32,
  <https://doi.org/10.1145/1568318.1568320>.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Databases.GeneralizedHypertreewidth

open Set

universe u

variable {V : Type u}

/-- A generalized hypertree decomposition of a finite hypergraph `H`. It consists of a finite tree
`T`, a vertex bag `χ(s) ⊆ V(H)` at every tree node, and a finite set `λ(s) ⊆ E(H)` of hyperedges at
every node. Every hyperedge lies in a bag, the nodes whose bags contain a fixed vertex are
preconnected, and each bag is contained in the union of the hyperedges in its label.

`Preconnected` expresses the source's running-intersection condition and lets a vertex that occurs
in no bag satisfy it vacuously. The tree itself is nonempty because it is a `SimpleGraph.IsTree`.
There is no root and no special condition: omitting that extra condition is what makes the
decomposition generalized.

Source: Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory: Querying Data* (2022),
Definition 22.1, pp. 183–184. -/
structure GeneralizedHypertreeDecomposition (H : Hypergraph V) where
  /-- The number of tree nodes. -/
  nodeCount : ℕ
  /-- The finite decomposition tree. -/
  tree : SimpleGraph (Fin nodeCount)
  /-- The decomposition graph is a tree. -/
  isTree : tree.IsTree
  /-- The vertex bag `χ(s)` at each tree node. -/
  bag : Fin nodeCount → Set V
  /-- Every bag contains only vertices of the hypergraph. -/
  bag_subset_vertexSet : ∀ s, bag s ⊆ H.vertexSet
  /-- The finite set `λ(s)` of hyperedges covering the bag at each tree node. -/
  edgeCover : Fin nodeCount → Finset (Set V)
  /-- Every selected covering edge is an edge of the hypergraph. -/
  edgeCover_subset_edgeSet : ∀ s, (edgeCover s : Set (Set V)) ⊆ H.edgeSet
  /-- Every hyperedge is contained in some bag. -/
  edge_subset_bag : ∀ e ∈ H.edgeSet, ∃ s, e ⊆ bag s
  /-- The nodes whose bags contain a fixed vertex satisfy the running-intersection condition. -/
  connected : ∀ v ∈ H.vertexSet, (tree.induce {s | v ∈ bag s}).Preconnected
  /-- Every bag is covered by its selected hyperedges. -/
  bag_subset_sUnion_edgeCover : ∀ s, bag s ⊆ ⋃₀ (edgeCover s : Set (Set V))

namespace GeneralizedHypertreeDecomposition

/-- The width of a generalized hypertree decomposition: the largest number `|λ(s)|` of covering
hyperedges selected at any tree node. The maximum is over the nonempty finite decomposition tree.

Source: Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory: Querying Data* (2022),
following Definition 22.1, p. 184. -/
def width {H : Hypergraph V} (D : GeneralizedHypertreeDecomposition H) : ℕ :=
  Finset.univ.sup fun s => (D.edgeCover s).card

end GeneralizedHypertreeDecomposition

/-- The set of widths attained by generalized hypertree decompositions of `H`. -/
def widthValues (H : Hypergraph V) : Set ℕ :=
  {k | ∃ D : GeneralizedHypertreeDecomposition H, D.width = k}

/-- A generalized-hypertreewidth assignment gives every finite hypergraph its least attained
decomposition width. The `IsLeast` field fixes the value uniquely. -/
structure Assignment where
  /-- The generalized hypertreewidth assigned to a hypergraph with finitely many vertices. -/
  width : (V : Type u) → (H : Hypergraph V) → H.vertexSet.Finite → ℕ
  /-- The assigned value is the least width of a generalized hypertree decomposition. -/
  isLeast : ∀ (V : Type u) (H : Hypergraph V) (hH : H.vertexSet.Finite),
    IsLeast (widthValues H) (width V H hH)

end Cslib.Databases.GeneralizedHypertreewidth

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

open Set Cslib.Databases.GeneralizedHypertreewidth

/-- The hypergraph `H_q` of a conjunctive query `Q`: its vertices are exactly the variables in the
head or body, and its hyperedges are the sets of variables occurring in body atoms. Constants
contribute no vertices, repeated variables count once, and equal variable sets from different atoms
collapse to one hyperedge.

Source: Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory: Querying Data* (2022), the
definition preceding Definition 18.4, p. 154. -/
def Query.hypergraph (Q : Query) : Hypergraph ℕ where
  vertexSet := Q.varOrder.toFinset
  edgeSet := {e | ∃ a ∈ Q.body, e = (a.2.flatMap Term.vars).toFinset}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e ⟨a, ha, rfl⟩ v hv
    simp only [Finset.mem_coe, List.mem_toFinset] at hv ⊢
    simp only [Query.varOrder, List.mem_dedup, List.mem_append]
    exact Or.inr (List.mem_flatMap.mpr ⟨a, ha, hv⟩)

/-- The generalized hypertreewidth of a conjunctive query is the generalized hypertreewidth
assigned to its associated hypergraph. -/
def Query.generalizedHypertreewidth
    (W : Cslib.Databases.GeneralizedHypertreewidth.Assignment) (Q : Query) : ℕ :=
  W.width ℕ Q.hypergraph (by
    rw [Query.hypergraph]
    exact Set.toFinite _)

/-- `GHW(k)` is the class of conjunctive queries of generalized hypertreewidth at most `k`. -/
def GHW (W : Cslib.Databases.GeneralizedHypertreewidth.Assignment) (k : ℕ) : Set Query :=
  {Q | Q.generalizedHypertreewidth W ≤ k}

end Cslib.Databases.ConjunctiveQueries.WithConstants

namespace Cslib.Databases.GeneralizedHypertreewidth

open Cslib.Databases.ConjunctiveQueries.WithConstants

/-- **Generalized hypertree decompositions and generalized hypertreewidth.** This assignment gives
every finite hypergraph the least width attained by one of its generalized hypertree
decompositions. For a conjunctive query `Q`, its width is that of `Q.hypergraph`; `GHW(k)` is the
set of queries of width at most `k`, and `GHW(k)` is a proper subset of `GHW(k + 1)` for every
`k ≥ 1`.

The definition includes all finite hypergraphs, including the empty hypergraph. For the empty
hypergraph, the one-node tree with empty bag and empty edge cover is a decomposition of width zero,
so the least width is zero. A query with no variables likewise has width zero. More generally,
isolated vertices need not occur in a bag: the source's running-intersection condition is
represented by `Preconnected`, as in the repository's existing GENERALIZED HYPERTREE WIDTH AT MOST
3 formalization.

Source: Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory: Querying Data* (2022),
Definitions 22.1 and 22.2 and the discussion following them, pp. 183–184. -/
public def_wanted generalizedHypertreewidth :
    {W : Assignment.{0} // ∀ k, 1 ≤ k → GHW W k ⊂ GHW W (k + 1)}

end Cslib.Databases.GeneralizedHypertreewidth
