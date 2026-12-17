/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.UnrootedNetworkNNITriangle
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases

/-! # Triangle expansion of the tripod and a fixed-label NNI between quartets -/

@[expose] public section

namespace Phylogenetics.UnrootedNetworkTest

open UnrootedNetwork

private abbrev tripod : UnrootedNetwork (Fin 3) where
  Vertex := Fin 4
  graph := SimpleGraph.starGraph 3
  connected := SimpleGraph.connected_starGraph _
  leaf := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  leaf_degree x := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    apply SimpleGraph.degree_starGraph_of_ne_center
    exact Fin.ne_of_lt x.castSucc_lt_last
  internal_degree v h := by
    have hv : v = 3 := by
      fin_cases v <;> first | rfl | exact (h ⟨0, rfl⟩).elim | exact (h ⟨1, rfl⟩).elim |
        exact (h ⟨2, rfl⟩).elim
    subst v
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
      SimpleGraph.degree_starGraph_center]
    rfl

private theorem center_internal : (3 : tripod.Vertex) ∉ Set.range tripod.leaf := by
  rintro ⟨x, hx⟩
  exact (Fin.ne_of_lt x.castSucc_lt_last) hx

example : tripod.reticulation = 0 := by
  have h := tripod.card_vertex_add_two
  change Nat.card (Fin 4) + 2 = 2 * (Nat.card (Fin 3) + _) at h
  simp only [Nat.card_fin] at h
  omega

example : (tripod.expand 3 center_internal).reticulation = 1 := by
  rw [reticulation_expand]
  have h := tripod.card_vertex_add_two
  change Nat.card (Fin 4) + 2 = 2 * (Nat.card (Fin 3) + _) at h
  simp only [Nat.card_fin] at h
  omega

example : ¬ Relation.ReflTransGen NNI tripod.shape (tripod.expand 3 center_internal).shape := by
  intro h
  have he := reticulation_eq_of_nni_path h
  rw [reticulation_expand] at he
  omega

example : Triangle tripod.shape (tripod.expand 3 center_internal).shape :=
  triangle_expand tripod 3 center_internal

-- The two endpoints have different ranks, so they cannot be joined inside one diameter tier,
-- but the shared whole-network graph does join them.
example : (WantedExt.Biology.NNIDiameterWanted.networkGraph (Fin 3)).Reachable
    tripod.shape (tripod.expand 3 center_internal).shape :=
  (networkGraph_reachable_iff _ _).mpr (.single (Or.inr (Or.inl (triangle_expand _ _ _))))

open WantedExt.Biology.NNIDiameterWanted

-- Leaves 0,1,2,3 have the same labels in both graphs. Vertices 4 and 5 are the two ends
-- of the internal edge. Crossing exchanges the attachments of leaves 1 and 2 only.
private abbrev quartetGraph (cross : Bool) : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet (↑({s(0, 4), s((if cross then 2 else 1), 4), s(4, 5),
    s((if cross then 1 else 2), 5), s(3, 5)} : Finset (Sym2 (Fin 6))))

private theorem leaf_iff : ∀ c (v : Fin 6), (quartetGraph c).degree v = 1 ↔ v.val < 4 := by
  decide

private abbrev quartet (c : Bool) : Network (Fin 4) where
  vertexCount := 6
  graph := quartetGraph c
  connected := by
    have near : ∀ b (v : Fin 6), v = 4 ∨ (quartetGraph b).Adj 4 v ∨
        ((quartetGraph b).Adj 4 5 ∧ (quartetGraph b).Adj 5 v) := by decide
    have fromFour (v : Fin 6) : (quartetGraph c).Reachable 4 v := by
      rcases near c v with rfl | h | ⟨h, h'⟩
      · exact .rfl
      · exact h.reachable
      · exact h.reachable.trans h'.reachable
    exact ⟨fun x y => (fromFour x).symm.trans (fromFour y)⟩
  label := {
    toFun x := ⟨⟨x.val, by omega⟩, (leaf_iff c _).mpr x.isLt⟩
    invFun y := ⟨y.val.val, (leaf_iff c _).mp y.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  binary := by decide +revert

private theorem quartetStep : IsNNIStep (quartet false) (quartet true) := by
  refine ⟨1, 4, 5, 2, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ⟨Equiv.refl _, ?_⟩, fun _ => rfl⟩
  intro x y
  change (quartetGraph true).Adj x y ↔ _
  simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  decide +revert

-- Distinct labelled shapes, not just two ways of numbering a single shape: taxa 0 and 1
-- share a neighbor before the move and do not share one afterwards.
private def firstTwoShareNeighbor (s : NetworkClass (Fin 4)) : Prop :=
  Quot.lift (fun N : Network (Fin 4) => ∃ v, N.graph.Adj (N.label 0) v ∧
    N.graph.Adj (N.label 1) v) (by
      rintro N M ⟨e, hl⟩
      apply propext
      constructor
      · rintro ⟨v, h₀, h₁⟩
        exact ⟨e v, hl 0 ▸ e.map_adj_iff.mpr h₀, hl 1 ▸ e.map_adj_iff.mpr h₁⟩
      · rintro ⟨w, h₀, h₁⟩
        obtain ⟨v, rfl⟩ := e.toEquiv.surjective w
        rw [← hl 0] at h₀
        rw [← hl 1] at h₁
        exact ⟨v, e.map_adj_iff.mp h₀, e.map_adj_iff.mp h₁⟩) s

example : NNI (Quot.mk Network.Iso (quartet false)) (Quot.mk Network.Iso (quartet true)) := by
  refine ⟨?_, Or.inl ⟨_, _, rfl, rfl, quartetStep⟩⟩
  intro h
  have before : firstTwoShareNeighbor (Quot.mk Network.Iso (quartet false)) :=
    ⟨4, by decide, by decide⟩
  have after : ¬ firstTwoShareNeighbor (Quot.mk Network.Iso (quartet true)) := by
    change ¬ ∃ v : Fin 6, (quartetGraph true).Adj 0 v ∧ (quartetGraph true).Adj 1 v
    decide
  exact after (h ▸ before)

end Phylogenetics.UnrootedNetworkTest
