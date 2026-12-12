/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matching.GallaiEdgeCover
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! Tests for both extremal witnesses, an isolated vertex, and the empty graph. -/

namespace MathlibExt.Combinatorics.Matching.GallaiTests

open SimpleGraph

private def endEdges : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
private theorem endCover : IsEdgeCover (pathGraph 4) endEdges := by unfold IsEdgeCover; decide

private theorem forcedEdge {V : Type*} {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (h : IsEdgeCover G F) (v w : V) (only : ∀ t, G.Adj v t → t = w) : s(v, w) ∈ F := by
  obtain ⟨e, he, hv⟩ := h.2 v
  have adj : G.Adj v (Sym2.Mem.other hv) := by
    apply (mem_edgeSet G).mp
    rw [Sym2.other_spec hv]; exact h.1 _ he
  rw [← only _ adj, Sym2.other_spec hv]
  exact he

private theorem endsForced {F} (h : IsEdgeCover (pathGraph 4) F) : endEdges ⊆ F := by
  have fl := forcedEdge h 0 1 (by decide)
  have fr := forcedEdge h 3 2 (by decide)
  rw [Sym2.eq_swap] at fr
  intro e he
  simp only [endEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> assumption

private theorem endMin (F) (h : IsEdgeCover (pathGraph 4) F) : endEdges.card ≤ F.card :=
  Finset.card_le_card (endsForced h)

-- Both end edges are necessary. The middle edge alone is an inclusion-maximal matching,
-- but that edge belongs to no two-edge cover.
example : edgeCoverNum (pathGraph 4) = 2 := endCover.edgeCoverNum_eq_card endMin

example : ∃ M : (pathGraph 4).Subgraph, IsMaximumMatching (pathGraph 4) M ∧
    M.edgeSet ⊆ (endEdges : Set (Sym2 (Fin 4))) ∧ endEdges.card + M.edgeSet.ncard = 4 :=
  endCover.exists_maximum_matching_subset endMin

example : ∀ e ∈ (pathGraph 4).edgeFinset, (1 : Fin 4) ∈ e ∨ (2 : Fin 4) ∈ e := by decide

example {F : Finset (Sym2 (Fin 4))} (h : IsEdgeCover (pathGraph 4) F) (hc : F.card = 2) :
    s((1 : Fin 4), 2) ∉ F := by
  have eq := Finset.eq_of_subset_of_card_le (endsForced h) (by rw [hc]; decide)
  rw [← eq]; decide

-- The star has no perfect matching. Every leaf forces a different edge of the cover.
private def spokes : Finset (Sym2 (Fin 5)) := {s(0, 1), s(0, 2), s(0, 3), s(0, 4)}
private theorem spokeCover : IsEdgeCover (starGraph (0 : Fin 5)) spokes := by
  unfold IsEdgeCover; decide
private theorem spokeMin (F) (h : IsEdgeCover (starGraph (0 : Fin 5)) F) :
    spokes.card ≤ F.card := by
  have force (i : Fin 5) (hi : i ≠ 0) : s(0, i) ∈ F := by
    rw [Sym2.eq_swap]
    exact forcedEdge h i 0 (fun _ ha => (starGraph_adj.mp ha).2.resolve_left hi)
  apply Finset.card_le_card
  intro e he
  simp only [spokes, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact force _ (by decide)

example : edgeCoverNum (starGraph (0 : Fin 5)) = 4 ∧ matchingNum (starGraph (0 : Fin 5)) = 1 := by
  have ec : edgeCoverNum (starGraph (0 : Fin 5)) = 4 := spokeCover.edgeCoverNum_eq_card spokeMin
  have g := edgeCoverNum_add_matchingNum (starGraph (0 : Fin 5)) (by decide)
  rw [ec] at g
  have h : 4 + matchingNum (starGraph (0 : Fin 5)) = 5 := by exact_mod_cast g
  exact ⟨ec, by omega⟩

-- No connectedness hypothesis: the graph of the two disjoint end edges has (ρ, ν) = (2, 2).
private def pairs : SimpleGraph (Fin 4) where
  Adj x y := x ≠ y ∧ x.val / 2 = y.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel pairs.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ x.val / 2 = y.val / 2))

example : edgeCoverNum pairs = 2 ∧ matchingNum pairs = 2 := by
  have hc : IsEdgeCover pairs endEdges := by unfold IsEdgeCover; decide
  have le : ∀ x y, pairs.Adj x y → (pathGraph 4).Adj x y := by decide
  have least (D) (hD : IsEdgeCover pairs D) : endEdges.card ≤ D.card := by
    apply endMin
    refine ⟨?_, hD.2⟩
    rintro ⟨x, y⟩ he
    exact le x y (hD.1 _ he)
  have ec : edgeCoverNum pairs = 2 := hc.edgeCoverNum_eq_card least
  have g := edgeCoverNum_add_matchingNum pairs (by decide)
  rw [ec] at g
  have h : 2 + matchingNum pairs = 4 := by exact_mod_cast g
  exact ⟨ec, by omega⟩

-- An isolated vertex is not incident to a graph edge; a diagonal pair is not an edge.
example : edgeCoverNum (⊥ : SimpleGraph Unit) = ⊤ := edgeCoverNum_eq_top_of_isolated () (by simp)
example : ¬ IsEdgeCover (⊥ : SimpleGraph Unit) {s((), ())} := by unfold IsEdgeCover; decide

example : edgeCoverNum (⊥ : SimpleGraph (Fin 0)) = 0 := by
  have hc : IsEdgeCover (⊥ : SimpleGraph (Fin 0)) ∅ := ⟨by simp, fun v => Fin.elim0 v⟩
  exact hc.edgeCoverNum_eq_card (fun _ _ => Nat.zero_le _)

end MathlibExt.Combinatorics.Matching.GallaiTests
