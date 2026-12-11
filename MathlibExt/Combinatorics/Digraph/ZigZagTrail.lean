/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import MathlibExt.Combinatorics.SimpleGraph.MaximalPathSupports

/-! # Zig-zag trails in digraphs -/

@[expose] public section

namespace Digraph

variable {V : Type*} (G : Digraph V)

/-- The arcs of a digraph are its ordered adjacent pairs, with tail first and head second.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §2, https://doi.org/10.1137/19M1297403. -/
abbrev Arc := {e : V × V // G.Adj e.1 e.2}

/-- Two distinct arcs of a digraph are adjacent in its zig-zag graph when their tails agree
or their heads agree. Sharing the head of one arc with the tail of the other does not suffice.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.1, https://doi.org/10.1137/19M1297403. -/
def zigZagGraph : SimpleGraph G.Arc where
  Adj e f := e ≠ f ∧ (e.val.1 = f.val.1 ∨ e.val.2 = f.val.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The incoming arcs at a vertex are the arcs whose head is that vertex.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §2, https://doi.org/10.1137/19M1297403. -/
def incoming (v : V) : Set G.Arc := {e | e.val.2 = v}

/-- The outgoing arcs at a vertex are the arcs whose tail is that vertex.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §2, https://doi.org/10.1137/19M1297403. -/
def outgoing (v : V) : Set G.Arc := {e | e.val.1 = v}

/-- If every vertex of a finite digraph has at most two incoming and at most two outgoing arcs,
then each arc has at most two neighbors in the zig-zag graph: at most one other arc at its head
and at most one other arc at its tail.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, proof of Theorem 4.2, https://doi.org/10.1137/19M1297403. -/
theorem ncard_zigZag_neighbors_le_two [Finite V]
    (hi : ∀ v, (G.incoming v).ncard ≤ 2) (ho : ∀ v, (G.outgoing v).ncard ≤ 2) (e : G.Arc) :
    (G.zigZagGraph.neighborSet e).ncard ≤ 2 := by
  let I := G.incoming e.val.2
  let O := G.outgoing e.val.1
  have heI : e ∈ I := rfl
  have heO : e ∈ O := rfl
  have hsub : G.zigZagGraph.neighborSet e ⊆ (I \ {e}) ∪ (O \ {e}) := by
    rintro f ⟨hne, h | h⟩
    · exact Or.inr ⟨h.symm, fun he => hne he.symm⟩
    · exact Or.inl ⟨h.symm, fun he => hne he.symm⟩
  calc
    _ ≤ _ := Set.ncard_le_ncard hsub
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ 2 := by
      rw [Set.ncard_sdiff_singleton_of_mem heI, Set.ncard_sdiff_singleton_of_mem heO]
      have h₁ : I.ncard ≤ 2 := hi _
      have h₂ : O.ncard ≤ 2 := ho _
      omega

/-- In a finite digraph with all in- and out-degrees at most two, an arc set is maximal among
sets admitting an ordering of distinct arcs in which consecutive arcs have equal heads or equal
tails if and only if it is a connected component of the zig-zag graph.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Theorem 4.2, https://doi.org/10.1137/19M1297403
(the proof only needs the degree bounds). -/
theorem maximal_zigZag_iff [Finite V] (hi : ∀ v, (G.incoming v).ncard ≤ 2)
    (ho : ∀ v, (G.outgoing v).ncard ≤ 2) (S : Set G.Arc) :
    Maximal G.zigZagGraph.IsPathSupport S ↔ ∃ C : G.zigZagGraph.ConnectedComponent, C.supp = S :=
  SimpleGraph.maximal_isPathSupport_iff (G.ncard_zigZag_neighbors_le_two hi ho)

end Digraph
