/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.CherryPickingUnrootedHybrid
import Mathlib.Data.Fintype.Powerset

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

-- No rank-one network can serve as the result of adding one cycle to the two-leaf edge.
example : ¬ ∃ N : Network Bool, N.reticulation = edgeNetwork.reticulation + 1 := by
  have ht : edgeNetwork.graph.IsTree := ⟨edgeNetwork.connected,
    .of_card_le_two (by change ENat.card Bool ≤ 2; simp)⟩
  have hc := ht.ncard_edgeSet_add_one
  have hzero : edgeNetwork.reticulation = 0 := by unfold Network.reticulation; omega
  rintro ⟨N, h⟩
  exact N.reticulation_ne_one_two_taxa (by simpa [hzero] using h)


end

section

open MathlibExt.Biology.Phylogenetics.TreeCount Phylogenetics.CherryPicking

-- Both endpoints in Theorem 4.2 exist on Unit, the drawing hypotheses hold, and the equality
-- is a proved zero-step case, not an implication with an empty graph-tree domain.
private abbrev oneTaxon : PhyloTree Unit := .singleton () (fun u => Subsingleton.elim u ())

example : oneTaxon.Draws (.leaf ()) ∧ oneTaxon.tbrDist oneTaxon = 0 ∧
    oneTaxon.tbrDist oneTaxon = minimumWeight Finset.univ ({.leaf ()} : Drawing Unit) {.leaf ()} :=
  ⟨rfl, rfl, PhyloTree.tbrDist_singleton_eq_minimumWeight () () _ _⟩

-- Search only the valid addresses in the drawing. The equivalence to the public predicate
-- lets the kernel decide negative cut examples, including all possible partners and edge sides.
private instance {X : Type} [DecidableEq X] (t : PlaneTree X) (A : Finset X) :
    Decidable (sideOrWhole t A) :=
  decidable_of_iff (∃ p ∈ t.nodes, (t.subtreeAt p).any (fun u => decide
    (u.leaves.toFinset = A ∨ t.leaves.toFinset \ u.leaves.toFinset = A)) = true) (by
    constructor
    · rintro ⟨p, _, hp⟩
      cases he : t.subtreeAt p with
      | none => simp [he] at hp
      | some u => exact ⟨p, u, he, by simpa only [he, Option.any_some, decide_eq_true_eq] using hp⟩
    · rintro ⟨p, u, he, ha⟩
      exact ⟨p, PlaneTree.mem_nodes_iff.mpr (by simp [he]), by simp [he, ha]⟩)

local instance {β : Type} (m : Multiset β) (p : β → Prop) [DecidablePred p] :
    Decidable (∃ a ∈ m, p a) := m.decidableExistsMultiset

private instance {X : Type} [DecidableEq X] (t : PlaneTree X) (A : Finset X) :
    Decidable (edgeSide t A) := by unfold edgeSide; infer_instance

private instance {X : Type} [DecidableEq X] (F : Drawing X) (x y : X) :
    Decidable (IsCherry F x y) := by unfold IsCherry; infer_instance

private instance {X : Type} [DecidableEq X] (F : Drawing X) (x : X) (A : Finset X) :
    Decidable (sideIn F x A) := by unfold sideIn; infer_instance

private abbrev twig (a b : Fin 6) : PlaneTree (Fin 6) := .node (.leaf a) (.leaf b)
private abbrev leftTriple : PlaneTree (Fin 6) := .node (twig 0 1) (.leaf 2)
private abbrev rightTriple : PlaneTree (Fin 6) := .node (.leaf 3) (twig 4 5)
private abbrev spine : Drawing (Fin 6) := {.node leftTriple rightTriple}
private abbrev fourPendant : Drawing (Fin 6) := {.node (.node (twig 0 1) (twig 2 3)) (twig 4 5)}
private abbrev differentPartner : Drawing (Fin 6) :=
  {.node (.node (twig 0 4) (.leaf 2)) (.node (.leaf 3) (twig 1 5))}

-- (a)(ii): cut the entire proper pendant triple ((0,1),2), not either cherry leaf.
example : CherryCut spine differentPartner 0 {leftTriple, rightTriple} differentPartner := by
  refine ⟨1, by decide, .inr (.inl ⟨⟨4, by decide, by decide⟩, rfl, {0, 1, 2},
    .inl ⟨2, by decide, by decide, by decide, .inr rfl⟩, _, Multiset.mem_singleton_self _,
    ?_, ?_, ?_⟩)⟩
  all_goals decide

-- (a)(iii): cut the other cherry (2,3) within the proper pendant quartet ((0,1),(2,3)).
example : CherryCut fourPendant differentPartner 0 {twig 2 3, .node (twig 0 1) (twig 4 5)}
    differentPartner := by
  refine ⟨1, by decide, .inr (.inl ⟨⟨4, by decide, by decide⟩, rfl, {2, 3},
    .inr ⟨2, 3, by decide, by decide, by decide, .inr (.inr rfl)⟩,
    _, Multiset.mem_singleton_self _, ?_, ?_, ?_⟩)⟩
  all_goals decide

private abbrev cutAtTwo : Drawing (Fin 6) := {twig 0 1, .node (.leaf 2) rightTriple}
private abbrev cutAtThree : Drawing (Fin 6) := {twig 4 5, .node leftTriple (.leaf 3)}

-- (b)(ii): 2 and 3 are a cherry in the first tree but neither is in a cherry in the spine.
-- The branch away from their path at 2 carries {0,1}; the one at 3 carries {4,5}.
example : CherryCut fourPendant spine 2 fourPendant cutAtTwo := by
  refine ⟨3, by decide, .inr (.inr ⟨?_, rfl, _, Multiset.mem_singleton_self _, ?_, ?_,
    {0, 1}, ?_, ?_, ?_, ?_, ?_⟩)⟩
  · unfold unpaired isolated inCherry
    decide
  all_goals decide

example : CherryCut fourPendant spine 3 fourPendant cutAtThree := by
  refine ⟨2, by decide, .inr (.inr ⟨?_, rfl, _, Multiset.mem_singleton_self _, ?_, ?_,
    {4, 5}, ?_, ?_, ?_, ?_, ?_⟩)⟩
  · unfold unpaired isolated inCherry
    decide
  all_goals decide

-- Swapping only the chosen leaf invalidates that latter cut, even allowing the forest roles
-- to be reversed. Check all possible sides, not just the failure of the {4,5} witness.
example : ¬(CherryCut fourPendant spine 2 fourPendant cutAtThree ∨
    CherryCut spine fourPendant 2 cutAtThree fourPendant) := by
  have changed : cutAtThree ≠ spine := by decide
  have noSide : ¬ ∃ t ∈ spine, ∃ A : Finset (Fin 6), 2 ∉ A ∧ edgeSide t A ∧
      edgeSide t (insert 2 A) ∧ cutAtThree = cutSide spine t A := by decide
  rintro (⟨y, _, hmove⟩ | ⟨y, hxy, _⟩)
  · rcases hmove with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, t, ht, _, _, A, hx, _, ha, hax, hcut⟩
    · exact changed h
    · exact changed h
    · exact noSide ⟨t, ht, A, hx, ha, hax, hcut⟩
  · exact (show ¬inCherry spine 2 by unfold inCherry; decide) ⟨y, hxy⟩

end
