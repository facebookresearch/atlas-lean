/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Combinatorics.MinimumDegree.Compression
import Mathlib.Combinatorics.SimpleGraph.Star

open SimpleGraph MathlibExt.Combinatorics.Matching Cslib.Combinatorics.MinimumDegree

namespace MinimumDegreeTests

private instance {A V : Type} [Fintype A] [DecidableEq V] (E : A → A → Prop)
    [DecidableRel E] (f : A → V) : DecidableRel (blockArc E f) := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ ∃ i j, f i = x ∧ f j = y ∧ E i j))

private instance {A V : Type} [Fintype A] [DecidableEq V] (E : A → A → Prop)
    [DecidableRel E] (f : A → V) : DecidableRel (neighbors E f).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (blockArc E f x y ∨ blockArc E f y x)))

private instance {A V : Type} [Fintype A] [DecidableEq V] (E : A → A → Prop)
    [DecidableRel E] (f : A → V) : DecidableRel (bidirected E f).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ ((blockArc E f x y ∧ blockArc E f y x) ∨
    (blockArc E f y x ∧ blockArc E f x y))))

private instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    DecidableRel (afterPair G a b).Adj := fun _ _ => decidable_of_iff _ afterPair_adj.symm

private def score {V : Type*} [Fintype V] (D G : SimpleGraph V)
    [DecidableRel D.Adj] [DecidableRel G.Adj] (x : V) : ℕ :=
  (Finset.univ.filter (G.Adj x)).card + (Finset.univ.filter fun y => G.Adj x y ∧ D.Adj x y).card

private theorem score_eq {V : Type*} [Fintype V] (D G : SimpleGraph V)
    [DecidableRel D.Adj] [DecidableRel G.Adj] (x : V) : arcDegree D G x = score D G x := by
  unfold arcDegree score
  congr 1 <;> rw [Set.ncard_eq_toFinset_card'] <;> apply congrArg Finset.card <;> ext y <;>
    rw [Set.mem_toFinset, Finset.mem_filter] <;> simp [Set.mem_inter_iff]

private theorem least {V : Type*} [Fintype V] {D G : SimpleGraph V}
    [DecidableRel D.Adj] [DecidableRel G.Adj] {a : V}
    (h : ∀ x, (∃ y, G.Adj x y) → score D G a ≤ score D G x) :
    ∀ x, (G.neighborSet x).Nonempty → arcDegree D G a ≤ arcDegree D G x := by
  simpa only [score_eq, nonempty_neighborSet] using h

private abbrev net (x y : Fin 6) : Prop :=
  (x,y) ∈ ([(0,2),(0,4),(0,5),(1,2),(1,3)] : List (Fin 6 × Fin 6))

private instance : DecidableRel net := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

private abbrev G := neighbors net id
private abbrev D := bidirected net id

private def firstBad : Round D G :=
  .pick (a := 3) (b := 1) (by decide) (least (by decide))
    (.pick (a := 2) (b := 0) (by decide) (least (by decide))
      (.done (eq_bot_iff_forall_not_adj.mpr (by decide))))

example : firstBad.merges = 2 := rfl
example : firstBad.noLeaf = 0 := by
  simp only [firstBad, Round.noLeaf, score_eq]; decide

-- The same first-level maximum cardinality can lead to a star or a four-vertex path.
private def badLabels (i : Fin 6) : Fin 4 :=
  if i = 1 ∨ i = 3 then 0 else if i = 0 ∨ i = 2 then 1 else if i = 4 then 2 else 3

private def goodLabels (i : Fin 6) : Fin 4 :=
  if i = 0 ∨ i = 4 then 0 else if i = 1 ∨ i = 2 then 1 else if i = 3 then 2 else 3

private def firstGood : Round D G :=
  .pick (a := 4) (b := 0) (by decide) (least (by decide))
    (.pick (a := 2) (b := 1) (by decide) (least (by decide))
      (.done (eq_bot_iff_forall_not_adj.mpr (by decide))))

private def badHistory : History net 1 badLabels :=
  History.level History.start firstBad badLabels (by decide) (by
    simp only [firstBad, Round.selected, putPair_adj, Subgraph.not_bot_adj, or_false]; decide)

private def goodHistory : History net 1 goodLabels :=
  History.level History.start firstGood goodLabels (by decide) (by
    simp only [firstGood, Round.selected, putPair_adj, Subgraph.not_bot_adj, or_false]; decide)

private def secondBad : Round (bidirected net badLabels) (neighbors net badLabels) :=
  .pick (a := 0) (b := 1) (by decide) (least (by decide))
    (.done (eq_bot_iff_forall_not_adj.mpr (by decide)))

private def secondGood : Round (bidirected net goodLabels) (neighbors net goodLabels) :=
  .pick (a := 3) (b := 0) (by decide) (least (by decide))
    (.pick (a := 2) (b := 1) (by decide) (least (by decide))
      (.done (eq_bot_iff_forall_not_adj.mpr (by decide))))

-- A different *legal MDS history* beats the proposed unrestricted additive bound.
example : let bad := badHistory.next secondBad
    let good := goodHistory.next secondGood
    bad.merges = 3 ∧ bad.noLeaf = 0 ∧ good.merges = 4 ∧ bad.merges + bad.noLeaf < good.merges := by
  simp only [History.next, History.merges, History.noLeaf, badHistory, goodHistory, firstBad,
    firstGood, secondBad, secondGood, Round.merges, Round.noLeaf, score_eq]
  decide

-- Minimum degree two does not make an arbitrary edge safe. Vertex 3 has two neighbors.
private def loss : SimpleGraph (Fin 6) := .fromRel fun x y =>
  (x,y) ∈ ([(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(2,3)] : List (Fin 6 × Fin 6))

private instance : DecidableRel loss.Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∈ _ ∨ _ ∈ _)))

private def loseOne : Round ⊥ loss :=
  .pick (a := 3) (b := 0) (by decide) (least (by decide))
    (.pick (a := 4) (b := 1) (by decide) (least (by decide))
      (.done (eq_bot_iff_forall_not_adj.mpr (by decide))))

private def keepAll : Round ⊥ loss :=
  .pick (a := 3) (b := 2) (by decide) (least (by decide))
    (.pick (a := 0) (b := 4) (by decide) (least (by decide))
      (.pick (a := 1) (b := 5) (by decide) (least (by decide))
        (.done (eq_bot_iff_forall_not_adj.mpr (by decide)))))

example : matchingNum loss = 3 ∧ loseOne.merges = 2 ∧ loseOne.noLeaf = 1 ∧
    Maximal Subgraph.IsMatching loseOne.selected ∧ ¬IsMaximumMatching loss loseOne.selected := by
  have lo := ncard_le_matchingNum keepAll.isMatching
  rw [keepAll.ncard_selected] at lo
  change 3 ≤ matchingNum loss at lo
  have hl : loseOne.noLeaf = 1 := by simp only [loseOne, Round.noLeaf, score_eq]; decide
  have hi := loseOne.opt_le
  rw [hl] at hi
  change matchingNum loss ≤ min (2 * 2) (2 + 1) at hi
  refine ⟨by omega, rfl, hl, loseOne.maximal, fun h => ?_⟩
  have := h.ncard_eq_matchingNum
  rw [loseOne.ncard_selected] at this
  change 2 = matchingNum loss at this
  omega

-- Two disconnected edges and an isolated vertex; every tie choice is a leaf choice.
private def components : SimpleGraph (Fin 5) := .fromRel fun x y =>
  (x,y) ∈ ([(0,1),(2,3)] : List (Fin 5 × Fin 5))

private instance : DecidableRel components.Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∈ _ ∨ _ ∈ _)))

private def componentRound : Round ⊥ components :=
  .pick (a := 3) (b := 2) (by decide) (least (by decide))
    (.pick (a := 0) (b := 1) (by decide) (least (by decide))
      (.done (eq_bot_iff_forall_not_adj.mpr (by decide))))

example : IsMaximumMatching components componentRound.selected ∧ componentRound.merges = 2 := by
  refine ⟨componentRound.maximum_of_noLeaf_eq_zero ?_, rfl⟩
  simp only [componentRound, Round.noLeaf, score_eq]; decide

-- Original reactions, rather than current graph vertices, are counted in these fibers.
example : (badLabels ⁻¹' ({0} : Set (Fin 4))).ncard = 2 ∧
    (badLabels ⁻¹' ({2} : Set (Fin 4))).ncard = 1 := by
  have h₀ : badLabels ⁻¹' ({0} : Set (Fin 4)) = ({1,3} : Set (Fin 6)) := by
    ext x; change badLabels x = 0 ↔ x = 1 ∨ x = 3; decide +revert
  have h₂ : badLabels ⁻¹' ({2} : Set (Fin 4)) = ({4} : Set (Fin 6)) := by
    ext x; change badLabels x = 2 ↔ x = 4; decide +revert
  rw [h₀, h₂, Set.ncard_pair (by decide), Set.ncard_singleton]
  exact ⟨rfl, rfl⟩

-- Two directions between the same endpoints contribute two, not one, to the source degree.
example : arcDegree (⊤ : SimpleGraph (Fin 2)) ⊤ 0 = 2 := by rw [score_eq]; decide

-- A completed round on the empty graph makes no merges, including on the empty vertex type.
example : (Round.done (D := ⊥) (G := (⊥ : SimpleGraph (Fin 0))) rfl).merges = 0 := rfl

-- The natural-number score is not a degree on an infinite star. No edge of that
-- graph can start a round, even though its center has a neighbor.
example : ¬Nonempty (Round ⊥ (starGraph (0 : ℕ))) := by
  rintro ⟨r⟩
  cases r with
  | done h =>
    have he : (starGraph (0 : ℕ)).Adj 0 1 := by decide
    rw [h] at he
    exact he.elim
  | pick _ _ _ => exact not_finite ℕ

end MinimumDegreeTests
