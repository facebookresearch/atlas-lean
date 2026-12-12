/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.Domination.SpanningTreeLeaves
import Mathlib.Combinatorics.SimpleGraph.Star

/-! Extremal witnesses on small graphs, including the exceptional two-vertex tree. -/

namespace SimpleGraph.LeafDominationTests

private theorem single_dominates_top {n : ℕ} (v : Fin n) :
    (⊤ : SimpleGraph (Fin n)).IsConnectedDominating ({v} : Set (Fin n)) := by
  constructor
  · intro w; by_cases h : w = v
    · exact Or.inl h
    · exact Or.inr ⟨v, rfl, Ne.symm h⟩
  · constructor
    intro x y; rw [Subsingleton.elim x y]

private theorem top_min {n : ℕ} (v : Fin n) :
    (⊤ : SimpleGraph (Fin n)).connectedDominationNumber = 1 := by
  let G : SimpleGraph (Fin n) := ⊤
  have low : G.connectedDominationNumber ≤ 1 := by
    apply Nat.sInf_le
    exact ⟨{v}, Finset.card_singleton _, by simpa [G] using single_dominates_top v⟩
  have positive : 1 ≤ G.connectedDominationNumber := by
    have hu : G.Connected := by
      let _ : Nonempty (Fin n) := ⟨v⟩
      exact connected_top
    obtain ⟨D, hd, hD⟩ := hu.exists_minimum_connectedDominating
    obtain ⟨w, hw⟩ := hD.2.nonempty
    exact hd ▸ Finset.card_pos.mpr ⟨w, hw⟩
  exact le_antisymm low positive

-- All vertices have degree three in the ambient complete graph, yet a spanning tree
-- can have exactly the three noncenter vertices as leaves.
example : (⊤ : SimpleGraph (Fin 4)).maxSpanningTreeLeaves = 3 := by
  have sum := (connected_top (V := Fin 4)).connectedDominationNumber_add_maxSpanningTreeLeaves
    (by decide)
  rw [top_min (0 : Fin 4)] at sum
  change 1 + (⊤ : SimpleGraph (Fin 4)).maxSpanningTreeLeaves = 4 at sum
  omega

example : ∃ T : SimpleGraph (Fin 4), T ≤ ⊤ ∧ T.IsTree ∧ T.leafVertices = ({0} : Finset (Fin 4))ᶜ ∧
    T.leafVertices.card = (⊤ : SimpleGraph (Fin 4)).maxSpanningTreeLeaves := by
  apply IsConnectedDominating.exists_max_leaf_tree (G := ⊤)
  · simpa using single_dominates_top (0 : Fin 4)
  · rw [top_min (0 : Fin 4)]; rfl
  · decide


private def middle : Finset (Fin 4) := {1, 2}

private theorem middle_cds : (pathGraph 4).IsConnectedDominating (middle : Set (Fin 4)) := by
  constructor
  · unfold IsDominating; decide
  · let _ : Nonempty (middle : Set (Fin 4)) := ⟨⟨1, by decide⟩⟩
    constructor
    intro x y
    by_cases e : x = y
    · rw [e]
    have h : ∀ a ∈ middle, ∀ b ∈ middle, a ≠ b → (pathGraph 4).Adj a b := by decide
    exact (show ((pathGraph 4).induce (middle : Set (Fin 4))).Adj x y from
      h _ x.property _ y.property (fun eq => e (Subtype.ext eq))).reachable

private theorem path_min : (pathGraph 4).connectedDominationNumber = 2 := by
  have upper : (pathGraph 4).connectedDominationNumber ≤ middle.card := Nat.sInf_le
    ⟨middle, rfl, middle_cds⟩
  obtain ⟨D, hd, hD⟩ := (connected_pathGraph_add_one 3).exists_minimum_connectedDominating
  have bothEnds : ∀ F ∈ (Finset.univ : Finset (Fin 4)).powerset,
      (∀ v : Fin 4, v ∈ F ∨ ∃ w ∈ F, (pathGraph 4).Adj w v) → 2 ≤ F.card := by decide
  change D.card = (pathGraph 4).connectedDominationNumber at hd
  have lower := bothEnds D (Finset.mem_powerset.mpr (Finset.subset_univ _)) hD.1
  have two : middle.card = 2 := by decide
  omega

example : (pathGraph 4).connectedDominationNumber = 2 ∧
    (pathGraph 4).maxSpanningTreeLeaves = 2 := by
  have sum := (connected_pathGraph_add_one 3).connectedDominationNumber_add_maxSpanningTreeLeaves
    (by decide)
  rw [path_min] at sum
  change 2 + (pathGraph 4).maxSpanningTreeLeaves = 4 at sum
  exact ⟨path_min, by omega⟩

-- At order two both vertices of K₂ are leaves, so deleting them gives the empty,
-- non-dominating set. Its connected domination number is one rather than zero.
example : (⊤ : SimpleGraph (Fin 2)).connectedDominationNumber = 1 ∧
    (⊤ : SimpleGraph (Fin 2)).maxSpanningTreeLeaves = 2 := by
  let G : SimpleGraph (Fin 2) := ⊤
  have tree : G.IsTree := by
    have e : pathGraph 2 = G := by
      ext x y; exact (by decide : ∀ x y, (pathGraph 2).Adj x y ↔ G.Adj x y) x y
    rw [← e]; exact isTree_pathGraph_add_one 1
  have allLeaves : G.leafVertices = Finset.univ := by
    classical
    apply Finset.eq_univ_of_forall
    intro v; simp only [leafVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    apply degree_eq_one_iff_existsUnique_adj.mp
    change (⊤ : SimpleGraph (Fin 2)).degree v = 1
    simp
  have size : G.leafVertices.card = 2 := by rw [allLeaves]; decide
  refine ⟨top_min (0 : Fin 2), le_antisymm ?_ ?_⟩
  · unfold maxSpanningTreeLeaves
    refine csSup_le ?_ ?_
    · exact ⟨2, G, le_rfl, tree, size⟩
    rintro _ ⟨T, _, _, rfl⟩; exact Finset.card_le_univ _
  · unfold maxSpanningTreeLeaves
    refine le_csSup ⟨2, ?_⟩ ⟨G, le_rfl, tree, size⟩
    rintro _ ⟨T, _, _, rfl⟩; exact Finset.card_le_univ _

-- On P₄ no spanning tree has three leaves: the complementary threshold would permit
-- just one dominating vertex, and no single vertex sees both ends of the path.
example : ¬ ∃ T ≤ pathGraph 4, T.IsTree ∧ 3 ≤ T.leafVertices.card := by
  intro h
  obtain ⟨D, hD, small⟩ :=
    (exists_connectedDominating_iff_spanningTreeLeaves (pathGraph 4) (by decide) 1).mpr h
  have low : (pathGraph 4).connectedDominationNumber ≤ D.card := Nat.sInf_le ⟨D, rfl, hD⟩
  rw [path_min] at low
  omega

-- In an optimal K₄ spanning tree the unique nonleaf really is a minimum connected
-- dominating set of the original graph, not just of the tree.
example {T : SimpleGraph (Fin 4)} (ht : T.IsTree)
    (opt : T.leafVertices.card = (⊤ : SimpleGraph (Fin 4)).maxSpanningTreeLeaves) :
    (⊤ : SimpleGraph (Fin 4)).IsConnectedDominating (↑(T.leafVerticesᶜ) : Set (Fin 4)) ∧
      T.leafVerticesᶜ.card = 1 := by
  simpa only [top_min (0 : Fin 4)] using
    ht.compl_leaves_minimum_connectedDominating
      (G := (⊤ : SimpleGraph (Fin 4))) le_top opt (by decide)

end SimpleGraph.LeafDominationTests
