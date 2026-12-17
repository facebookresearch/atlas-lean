/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.LemkeHowson.EndpointPartners

/-! Two squares give four completely labelled pairs. The missing label determines
whether a pivot path exchanges the first bits or the second bits.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §6.7, pp. 176–178, explains the endpoint pairing in nondegenerate
bimatrix games. The two Boolean square graphs, their four labels and the partner checks for
missing labels 0 and 2 are constructed here, not taken from a game in the notes. -/

open MathlibExt.GameTheory.LemkeHowson SimpleGraph

namespace MathlibExtTest.GameTheory.LemkeHowson.EndpointPartners

private abbrev V := Bool × Bool

private abbrev square := (⊤ : SimpleGraph Bool) □ (⊤ : SimpleGraph Bool)

private instance : DecidableRel square.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.1 ≠ v.1 ∧ u.2 = v.2) ∨ (u.2 ≠ v.2 ∧ u.1 = v.1)))

private def labels (v : V) : Finset (Fin 4) :=
  {if v.1 then 1 else 0, if v.2 then 3 else 2}

private def labelledSquare : LabeledGraph V (Fin 4) 2 where
  graph := square
  label := labels
  card_label := by decide
  label_injective := by unfold Function.Injective; decide
  encard_neighborSet := by
    intro v
    rw [SimpleGraph.encard_neighborSet]
    exact congrArg Nat.cast (show square.degree v = 2 by decide +revert)
  existsUnique_pivot := by unfold ExistsUnique; decide

private def squares : LabeledGraphPair (Fin 4) V V 2 2 where
  card_labels := rfl
  left := labelledSquare
  right := labelledSquare
  artificial := ((false, false), (true, true))
  label_artificial := by decide

private def endpoint (i j : Bool) : {c // squares.IsCompletelyLabeled c} :=
  ⟨((i, j), (!i, !j)), by
    change labels (i, j) ∪ labels (!i, !j) = Finset.univ
    decide +revert⟩

-- With missing label 0 this tests both components, one of which does not contain the artificial pair.
private theorem partner_zero (j : Bool) : squares.endpointPartner 0 (endpoint false j) =
    endpoint true j := by
  apply (squares.endpointPartner_eq_iff ..).2
  refine ⟨fun h ↦ Bool.noConfusion (congrArg (fun e ↦ e.val.1.1) h), ?_⟩
  let mid : squares.configurations 0 := ⟨((true, j), (true, !j)), by
    change Finset.univ.erase 0 ⊆ labels (true, j) ∪ labels (true, !j)
    decide +revert⟩
  apply SimpleGraph.Reachable.trans (v := mid)
  · exact SimpleGraph.Adj.reachable (Or.inl ⟨Or.inl ⟨Bool.false_ne_true, rfl⟩, rfl⟩)
  · exact SimpleGraph.Adj.reachable (Or.inr ⟨Or.inl ⟨Bool.false_ne_true.symm, rfl⟩, rfl⟩)

-- Following the non-artificial path in reverse gives back the starting pair.
example : squares.endpointPartner 0 (endpoint true true) = endpoint false true := by
  rw [← partner_zero true]
  exact (squares.endpointPartner_involutive_and_ne 0).1 _

-- With missing label 2 the same artificial pair has a different partner.
example : squares.endpointPartner 2 (endpoint false false) = endpoint false true := by
  apply (squares.endpointPartner_eq_iff ..).2
  refine ⟨by decide, ?_⟩
  let mid : squares.configurations 2 := ⟨((false, true), (true, true)), by
    change Finset.univ.erase 2 ⊆ labels (false, true) ∪ labels (true, true)
    decide⟩
  apply SimpleGraph.Reachable.trans (v := mid)
  · exact SimpleGraph.Adj.reachable (Or.inl ⟨Or.inr ⟨by decide, rfl⟩, rfl⟩)
  · exact SimpleGraph.Adj.reachable (Or.inr ⟨Or.inr ⟨by decide, rfl⟩, rfl⟩)

#print axioms LabeledGraphPair.existsUnique_ne_reachable_completelyLabeled
#print axioms LabeledGraphPair.endpointPartner_involutive_and_ne

end MathlibExtTest.GameTheory.LemkeHowson.EndpointPartners
