/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NNIDistanceDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.NNIDistance

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MetaMathlibExt.Complexity.NPComplete.TBRDistance (TreeData IsPhyloTree toTree)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : NNIDistanceInstance) :
    nniDistanceDec (bitEncode i) = true ↔ WellFormed i ∧ NNIDistanceFeasible i := by
  simp [nniDistanceDec, bitDecode_bitEncode]

/-- The tree with one edge `0 - 1`, whose two vertices are the leaves of taxa `0` and `1`. -/
private abbrev edgeTree : TreeData := (2, [(0, 1)], [0, 1])

/-- The graph of `edgeTree` is a tree: its two vertices are adjacent, and a cycle needs three
vertices. -/
private theorem edgeTree_isTree : (TBRDistance.graph edgeTree).IsTree := by
  have hadj : (TBRDistance.graph edgeTree).Adj 0 1 := by decide
  refine ⟨SimpleGraph.Connected.mk fun u v => ?_, fun v c hc => ?_⟩
  · by_cases h : u = v
    · rw [h]
    · have : (TBRDistance.graph edgeTree).Adj u v := by revert u v; decide
      exact this.reachable
  · have h3 := hc.three_le_length
    have hlen := hc.support_nodup.length_le_card
    simp at hlen h3
    omega

/-- `edgeTree` is an unrooted binary phylogenetic tree on two taxa. -/
private theorem edgeTree_phylo : IsPhyloTree 2 edgeTree :=
  ⟨by decide, edgeTree_isTree, rfl, by decide, by decide, by decide, by decide⟩

/-- A tree is isomorphic to itself. -/
private theorem iso_refl {X : Type} (T : UnrootedBinaryTree X) : T.Iso T :=
  ⟨SimpleGraph.Iso.refl, fun _ => rfl⟩

/-- A tree is at nni distance `0` from itself. -/
private theorem self_feasible (K : ℕ) :
    NNIDistanceFeasible ((2, edgeTree, edgeTree, K) : NNIDistanceInstance) :=
  ⟨edgeTree_phylo, edgeTree_phylo, 0, fun _ => toTree edgeTree_phylo, Nat.zero_le _,
    iso_refl _, fun j => j.elim0, iso_refl _⟩

/-- The decision problem accepts the edge tree against itself with bound `0`. -/
example : nniDistanceDec (bitEncode ((2, edgeTree, edgeTree, 0) : NNIDistanceInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨edgeTree_phylo, edgeTree_phylo⟩, self_feasible 0⟩

/-- The quartet tree `01 | 23`: leaves `0, 1` on vertex `4` and leaves `2, 3` on vertex `5`. -/
private abbrev quartetA : TreeData := (6, [(0, 4), (1, 4), (2, 5), (3, 5), (4, 5)], [0, 1, 2, 3])

/-- The quartet tree `02 | 13`: leaves `0, 2` on vertex `4` and leaves `1, 3` on vertex `5`. -/
private abbrev quartetB : TreeData := (6, [(0, 4), (2, 4), (1, 5), (3, 5), (4, 5)], [0, 1, 2, 3])

/-- A quartet tree on the six vertices `0, …, 5` with internal edge `4 - 5` is a tree: every
vertex reaches `4`, and it has five edges. -/
private theorem quartet_isTree (t : TreeData) (ht : t.1 = 6)
    (hreach : ∀ v : Fin t.1, (TBRDistance.graph t).Reachable v ⟨4, by omega⟩)
    (hcard : Nat.card (TBRDistance.graph t).edgeSet + 1 = Nat.card (Fin t.1)) :
    (TBRDistance.graph t).IsTree := by
  have : Nonempty (Fin t.1) := ⟨⟨0, by omega⟩⟩
  exact SimpleGraph.isTree_iff_connected_and_card.2
    ⟨SimpleGraph.Connected.mk fun u v => (hreach u).trans (hreach v).symm, hcard⟩

/-- `quartetA` is an unrooted binary phylogenetic tree on four taxa. -/
private theorem quartetA_phylo : IsPhyloTree 4 quartetA := by
  refine ⟨by decide, quartet_isTree _ rfl (fun v => ?_) ?_, rfl, by decide, by decide,
    by decide, by decide⟩
  · have a04 : (TBRDistance.graph quartetA).Adj 0 4 := by decide
    have a14 : (TBRDistance.graph quartetA).Adj 1 4 := by decide
    have a25 : (TBRDistance.graph quartetA).Adj 2 5 := by decide
    have a35 : (TBRDistance.graph quartetA).Adj 3 5 := by decide
    have a54 : (TBRDistance.graph quartetA).Adj 5 4 := by decide
    fin_cases v
    · exact a04.reachable
    · exact a14.reachable
    · exact a25.reachable.trans a54.reachable
    · exact a35.reachable.trans a54.reachable
    · rfl
    · exact a54.reachable
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide

/-- `quartetB` is an unrooted binary phylogenetic tree on four taxa. -/
private theorem quartetB_phylo : IsPhyloTree 4 quartetB := by
  refine ⟨by decide, quartet_isTree _ rfl (fun v => ?_) ?_, rfl, by decide, by decide,
    by decide, by decide⟩
  · have a04 : (TBRDistance.graph quartetB).Adj 0 4 := by decide
    have a24 : (TBRDistance.graph quartetB).Adj 2 4 := by decide
    have a15 : (TBRDistance.graph quartetB).Adj 1 5 := by decide
    have a35 : (TBRDistance.graph quartetB).Adj 3 5 := by decide
    have a54 : (TBRDistance.graph quartetB).Adj 5 4 := by decide
    fin_cases v
    · exact a04.reachable
    · exact a15.reachable.trans a54.reachable
    · exact a24.reachable
    · exact a35.reachable.trans a54.reachable
    · rfl
    · exact a54.reachable
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide

/-- The quartets `01 | 23` and `02 | 13` are not isomorphic: leaves `0` and `1` share a
neighbour in the first tree but not in the second. -/
private theorem quartets_not_iso : ¬ (toTree quartetA_phylo).Iso (toTree quartetB_phylo) := by
  rintro ⟨e, he⟩
  have e0 : e (0 : Fin 6) = (0 : Fin 6) := he 0
  have e1 : e (1 : Fin 6) = (1 : Fin 6) := he 1
  have h0 := e.map_adj_iff.2 (show (TBRDistance.graph quartetA).Adj 0 4 by decide)
  have h1 := e.map_adj_iff.2 (show (TBRDistance.graph quartetA).Adj 1 4 by decide)
  have key : ∀ a b w : Fin 6, a = 0 → b = 1 → (TBRDistance.graph quartetB).Adj a w →
      (TBRDistance.graph quartetB).Adj b w → False := by decide
  exact key _ _ _ e0 e1 h0 h1

/-- With bound `0` the nni distance from `01 | 23` to `02 | 13` would make them isomorphic. -/
private theorem quartets_not_feasible :
    ¬ NNIDistanceFeasible ((4, quartetA, quartetB, 0) : NNIDistanceInstance) := by
  rintro ⟨h₁, h₂, k, S, hk, ⟨e₁, he₁⟩, -, ⟨e₂, he₂⟩⟩
  obtain rfl : k = 0 := Nat.le_zero.1 hk
  exact quartets_not_iso ⟨e₁.trans e₂, fun x => by
    change e₂ (e₁ _) = _
    rw [he₁ x]
    exact he₂ x⟩

/-- The decision problem rejects the quartets `01 | 23` and `02 | 13` with bound `0`, a
well-formed instance. -/
example : WellFormed ((4, quartetA, quartetB, 0) : NNIDistanceInstance) ∧
    nniDistanceDec (bitEncode ((4, quartetA, quartetB, 0) : NNIDistanceInstance)) = false :=
  ⟨⟨quartetA_phylo, quartetB_phylo⟩, by
    simp [nniDistanceDec, bitDecode_bitEncode, quartets_not_feasible]⟩

/-- Feasibility carries the proofs that both trees are phylogenetic, so every feasible instance
is well formed. -/
example (i : NNIDistanceInstance) (h : NNIDistanceFeasible i) : WellFormed i :=
  ⟨h.1, h.2.1⟩

/-- It rejects a leaf list naming the same vertex for both taxa: the leaves must be distinct. -/
example : nniDistanceDec (bitEncode ((2, (2, [(0, 1)], [0, 0]), edgeTree, 0) :
    NNIDistanceInstance)) = false := by
  have hw : ¬ WellFormed ((2, (2, [(0, 1)], [0, 0]), edgeTree, 0) : NNIDistanceInstance) :=
    fun h => absurd h.1.nodup (by decide)
  simp [nniDistanceDec, bitDecode_bitEncode, hw]

/-- It rejects two isolated vertices as a tree: their graph is not connected. -/
example : nniDistanceDec (bitEncode ((2, (2, [], [0, 1]), edgeTree, 0) :
    NNIDistanceInstance)) = false := by
  have hw : ¬ WellFormed ((2, (2, [], [0, 1]), edgeTree, 0) : NNIDistanceInstance) := by
    rintro ⟨h, -⟩
    obtain ⟨p⟩ := h.isTree.1.preconnected 0 1
    cases p with
    | cons ha _ => simp [Cslib.Complexity.Karp.edgeGraph] at ha
  simp [nniDistanceDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : nniDistanceDec [true] = false := by
  have h : bitDecode (α := NNIDistanceInstance) [true] = none := rfl
  simp [nniDistanceDec, h]

end MetaMathlibExt.Complexity.NPComplete.NNIDistance
