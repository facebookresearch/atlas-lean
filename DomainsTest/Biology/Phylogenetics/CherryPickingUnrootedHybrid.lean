/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.CherryPickingUnrootedHybrid
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Boundary cases for unrooted forest cherry picking -/

@[expose] public section

open MathlibExt.Biology.Phylogenetics.TreeCount Phylogenetics.CherryPicking

private def edge : Drawing Bool := {.node (.leaf true) (.leaf false)}
private def isolates : Drawing Bool := {.leaf false, .leaf true}

example : Picking {false} {.leaf false} {.leaf false} [] false := .last false

example : IsCherry edge true false := by
  refine ⟨by decide, _, Multiset.mem_singleton_self _, ?_, ?_, [], _, rfl, .inl ?_⟩
  all_goals decide

example : ∃ xs z, Picking {true, false} edge isolates xs z := by
  apply exists_picking <;> decide

private abbrev pair (x y : Fin 4) : PlaneTree (Fin 4) := .node (.leaf x) (.leaf y)
private abbrev q₁ : Drawing (Fin 4) := {.node (pair 0 1) (pair 2 3)}
private abbrev q₂ : Drawing (Fin 4) := {.node (pair 0 2) (pair 1 3)}

-- Conflicting quartets: cut the pendant edge of 0 in the first tree, delete the resulting
-- isolate, then delete two common cherries. The repeated pick of 0 costs exactly one cut.
example : Picking {0, 1, 2, 3} q₁ q₂ [(0, true), (0, false), (1, false), (2, false)] 3 := by
  have h₁ : IsCherry q₁ 0 1 := by
    refine ⟨by decide, _, Multiset.mem_singleton_self _, ?_, ?_, [false], _, rfl, .inl ?_⟩
    all_goals decide
  have h₂ : IsCherry q₂ 0 2 := by
    refine ⟨by decide, _, Multiset.mem_singleton_self _, ?_, ?_, [false], _, rfl, .inl ?_⟩
    all_goals decide
  refine .cut (F' := cutPendant q₁ 0) (G' := q₂) (by decide)
    (.inl ⟨1, h₁, .inl ⟨.inl ⟨2, by decide, h₂⟩, rfl, .inl rfl⟩⟩) ?_
  refine .delete (by decide) (.inr (.inl (Multiset.mem_cons_self ..))) ?_
  refine .delete (by decide) (.inl ⟨2, ?_, ?_⟩) ?_
  · change IsCherry ({.node (.leaf 1) (pair 2 3)} : Drawing (Fin 4)) 1 2
    refine ⟨by decide, _, Multiset.mem_singleton_self _, ?_, ?_, [true, true], _, rfl, .inr ?_⟩
    all_goals decide
  · change IsCherry ({.node (.leaf 2) (pair 1 3)} : Drawing (Fin 4)) 1 2
    refine ⟨by decide, _, Multiset.mem_singleton_self _, ?_, ?_, [true, true], _, rfl, .inr ?_⟩
    all_goals decide
  · have hc : IsCherry ({pair 2 3} : Drawing (Fin 4)) 2 3 := by
      refine ⟨by decide, _, Multiset.mem_singleton_self _, ?_, ?_, [], _, rfl, .inl ?_⟩
      all_goals decide
    exact .delete (by decide) (.inl ⟨3, hc, hc⟩) (.last 3)

example : minimumWeight ({()} : Finset Unit) ({.leaf ()} : Drawing Unit) {.leaf ()} = 0 :=
  (singleton_characterization ()).2

private def edgeNetwork : Network Bool where
  V := Bool
  graph := ⊤
  connected := SimpleGraph.connected_top
  label := {
    toFun := fun b => ⟨b, by rw [SimpleGraph.ncard_neighborSet]; cases b <;> decide⟩
    invFun := Subtype.val
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  binary := by intro b; rw [SimpleGraph.ncard_neighborSet]; cases b <;> decide

-- The edge and the forest of its two isolated endpoints share a displaying tree.
example : hybridNumber edge isolates = 0 := by
  have ht : edgeNetwork.graph.IsTree := ⟨edgeNetwork.connected,
    .of_card_le_two (by change ENat.card Bool ≤ 2; simp)⟩
  have hc : edgeNetwork.ComponentImage (.node (.leaf true) (.leaf false)) ({true} ∪ {false}) :=
    ⟨true, {true}, {false}, ⟨rfl, rfl⟩, .leaf (show true ≠ false by decide),
      (show Disjoint ({true} : Set Bool) {false} by simp), rfl⟩
  have he : edgeNetwork.ForestImage edge (({true} ∪ {false}) ∪ ∅) :=
    .cons hc .empty (by simp)
  have hi : edgeNetwork.ForestImage isolates ({false} ∪ ({true} ∪ ∅)) :=
    .cons (t := .leaf false) rfl (.cons (t := .leaf true) rfl .empty (by simp)) (by
      change Disjoint ({false} : Set Bool) ({true} ∪ ∅)
      simp)
  exact hybridNumber_eq_zero_of_tree_display edgeNetwork ht he hi

-- At two taxa the only admissible ranks are zero or at least two. In particular,
-- restoring a cut cannot always increase rank by exactly one in a simple network.
example (N : Network Bool) : N.reticulation ≠ 1 := by
  classical
  let _ := Fintype.ofFinite N.V
  let _ : Nontrivial N.V := ⟨⟨(N.label false).val, (N.label true).val,
    fun e => Bool.false_ne_true (N.label.injective (Subtype.ext e))⟩⟩
  let L := Finset.univ.filter fun v => N.graph.degree v ≤ 1
  let I := Finset.univ.filter fun v => ¬ N.graph.degree v ≤ 1
  have hl : L.card = 2 := by
    have e := Fintype.card_congr N.label
    simpa [L, Fintype.card_subtype, SimpleGraph.ncard_neighborSet] using e.symm
  have split : L.card + I.card = Fintype.card N.V :=
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) _)
  have h₁ (v) (hv : v ∈ L) : N.graph.degree v = 1 := by
    have hp := N.connected.preconnected.degree_pos_of_nontrivial v
    have hle : N.graph.degree v ≤ 1 := (Finset.mem_filter.mp hv).2
    omega
  have h₃ (v) (hv : v ∈ I) : N.graph.degree v = 3 := by
    have hp := (Finset.mem_filter.mp hv).2
    simpa only [SimpleGraph.ncard_neighborSet] using N.binary v
      (by rw [SimpleGraph.ncard_neighborSet]; exact Nat.lt_of_not_ge hp)
  have hs₁ : (∑ v ∈ L, N.graph.degree v) = L.card := by
    rw [Finset.sum_congr rfl h₁]; simp
  have hs₃ : (∑ v ∈ I, N.graph.degree v) = I.card * 3 := by
    rw [Finset.sum_congr rfl h₃]; simp
  have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v => N.graph.degree v ≤ 1) (fun v => N.graph.degree v)
  change (∑ v ∈ L, N.graph.degree v) + (∑ v ∈ I, N.graph.degree v) = _ at hs
  rw [hs₁, hs₃, N.graph.sum_degrees_eq_twice_card_edges, N.graph.edgeFinset_card] at hs
  intro hr
  change N.graph.edgeSet.ncard - (Nat.card N.V - 1) = 1 at hr
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hr
  have hv4 : Fintype.card N.V = 4 := by omega
  have hi2 : I.card = 2 := by omega
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hi2
  have ha : a ∈ I := by simp [he]
  have hb : b ∈ I := by simp [he]
  let x := (N.label false).val
  have hx : N.graph.degree x ≤ 1 := by
    simpa only [x, SimpleGraph.ncard_neighborSet] using (N.label false).property
  have adj (v) (hv : v ∈ I) : v ∈ N.graph.neighborFinset x := by
    have hd := h₃ v hv
    have hu := (N.graph.degree_eq_card_sub_one v).mp (by omega)
    exact (N.graph.mem_neighborFinset x v).mpr ((hu (by rintro rfl; omega)).symm)
  exact hab ((Finset.card_le_one.mp hx) a (adj a ha) b (adj b hb))

end
