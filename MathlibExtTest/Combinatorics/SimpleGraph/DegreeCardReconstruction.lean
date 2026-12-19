/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DegreeCardReconstruction
import Mathlib.Data.Fintype.Powerset

open SimpleGraph Finset

-- Start from the labeled path 0–1–2–3. Attach vertex 4 to 0 and i.
private abbrev attachAt (i : Fin 5) := fromRel (fun a b : Fin 5 =>
  (a.val + 1 = b.val ∧ b < 4) ∨ (a = 4 ∧ (b = 0 ∨ b = i)))
private instance (i : Fin 5) : DecidableRel (attachAt i).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧
    (((a.val + 1 = b.val ∧ b < 4) ∨ (a = 4 ∧ (b = 0 ∨ b = i))) ∨
     ((b.val + 1 = a.val ∧ a < 4) ∨ (b = 4 ∧ (a = 0 ∨ a = i))))))
private abbrev triangleTail := attachAt 1
private abbrev squareLeaf := attachAt 2

private abbrev survivors (v : Fin 5) := (↑({v}ᶜ : Set (Fin 5)))
-- For card 4, one of the two endpoints and one of the two internal path vertices
-- must be selected. There are four labeled completions, not four isomorphism classes.
example : (triangleTail.degreeCompletionSets 4).card = 4 ∧
    (triangleTail.degreeCompletionSets 3).card = 1 ∧
    (triangleTail.degreeCompletionSets 2).card = 3 := by
  have count (v : Fin 5) := triangleTail.card_degree_completion_count v
  change (triangleTail.degreeCompletionSets 4).card = _ ∧ _
  rw [show (triangleTail.degreeCompletionSets 4).card = _ from count 4,
    show (triangleTail.degreeCompletionSets 3).card = _ from count 3,
    show (triangleTail.degreeCompletionSets 2).card = _ from count 2]
  decide +kernel

-- Only the leaf 3 is completable. Any graph with this deck is reconstructed from
-- that card, despite the ambiguity at all four other vertices.
example : (∀ v, triangleTail.IsDegreeCompletable v ↔ v = 3) ∧
    ∀ (H : SimpleGraph (Fin 5)) (e : Fin 5 ≃ Fin 5),
      triangleTail.MatchesVertexDeck H e → Nonempty (triangleTail ≃g H) := by
  have which (v) : triangleTail.IsDegreeCompletable v ↔ v = 3 := by
    rw [degreeCompletable_iff]; revert v; decide +kernel
  exact ⟨which, fun H e h => MatchesVertexDeck.iso_of_degreeCompletable _ _ h (by decide) 3
    ((which 3).mpr rfl)⟩

-- The same card 4 and the same full degree multiset can in fact have nonisomorphic
-- completions. The first graph contains 014 as a triangle; the second has none.
example : Nonempty (triangleTail.induce {(4 : Fin 5)}ᶜ ≃g squareLeaf.induce {(4 : Fin 5)}ᶜ) ∧
    univ.val.map (triangleTail.degree ·) = univ.val.map (squareLeaf.degree ·) ∧
    ¬Nonempty (triangleTail ≃g squareLeaf) := by
  refine ⟨⟨{ Equiv.refl (survivors 4) with map_rel_iff' := ?_ }⟩, by decide +kernel, ?_⟩
  · exact (by decide +kernel : ∀ a b : survivors 4, squareLeaf.Adj a b ↔ triangleTail.Adj a b) _ _
  · rintro ⟨e⟩
    have none := (by decide +kernel : ∀ a b c, squareLeaf.Adj a b → squareLeaf.Adj b c →
      ¬squareLeaf.Adj a c) (e 0) (e 1) (e 4)
    exact none (e.toHom.map_adj (by decide : triangleTail.Adj 0 1))
      (e.toHom.map_adj (by decide : triangleTail.Adj 1 4))
      (e.toHom.map_adj (by decide : triangleTail.Adj 0 4))

-- The order-three hypothesis for reconstructing degrees from a full deck cannot
-- be dropped. Both cards of either graph on two vertices are isolated singletons.
example : (⊥ : SimpleGraph (Fin 2)).MatchesVertexDeck ⊤ (Equiv.refl _) ∧
    ¬Nonempty ((⊥ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) := by
  constructor
  · intro v
    refine ⟨{ Equiv.refl (↑({v}ᶜ : Set (Fin 2))) with map_rel_iff' := ?_ }⟩
    intro a b
    have same : a = b := Subtype.ext ((by decide : ∀ i j k : Fin 2, j ≠ i → k ≠ i → j = k)
      v a b a.prop b.prop)
    subst b; simp
  · rintro ⟨e⟩
    exact e.symm.toHom.map_adj (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by decide)

-- A nonregular connected example for the all-cards theorem: K₂,₄ has degrees 4
-- and 2 only. Any given isomorphism of two of its cards of matching shape extends,
-- not merely some choice of card identification.
private abbrev biclique := fromRel (fun a b : Fin 6 => a < 2 ∧ 2 ≤ b)
example (v w : Fin 6) (c : biclique.induce {v}ᶜ ≃g biclique.induce {w}ᶜ) :
    ∃ p : biclique ≃g biclique, p v = w ∧ ∀ i : ({v}ᶜ : Set (Fin 6)), p i = c i := by
  have all := biclique.all_degreeCompletable_iff.mpr
    (by decide +kernel : ∀ u w, biclique.degree u ≠ biclique.degree w + 1)
  exact exists_iso_extending_card_of_degree_multiset biclique biclique v w c rfl (all v)
