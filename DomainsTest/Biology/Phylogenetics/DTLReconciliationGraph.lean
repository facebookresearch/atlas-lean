/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.DTLReconciliationGraph
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-!
# A zero-cost boundary case for the undated reconciliation graph

The species tree is a cherry with leaves A and B. The gene tree has two cherries,
each labelled A,B in that order. No time or injectivity constraint is imposed.
-/

@[expose] public section

namespace DTLReconciliation

private def cherry : BinaryTree Unit := .node () .nil .nil

private def paired : BinaryTree Unit := .node () cherry cherry

private def leafSpecies (g : List Bool) : List Bool := [g.getLastD false]

-- Reject an ancestor on the transferred side; admit an incomparable target.
example : classify [false] [false] [] = none := by decide
example : classify [false] [false] [true] = some (.transfer, [false], [true]) := by decide
example : classify [] [false] [true] = some (.speciation, [false], [true]) := by decide
example : classify [] [false] [false] = some (.duplication, [], []) := by decide

example : cost (2 : ℕ) 5 3 [(([], []), .fork .duplication [] []),
    (([false], []), .loss false), (([true], []), .fork .transfer [] [true])] = 10 := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
/-- At zero duplication, transfer and loss cost, some finite rooted binary trees and leaf map
have 15 optimal mappings but 17 traversal event sets. Every mapping's event set is represented,
two traversal sets have no preimage, and no bijection between the two finite types exists.
The height certificate checks every source, so increasing the enumeration bound changes nothing.
Sources: counterexample derived here from Mawhorter and Libeskind-Hadas (2019), “Maximum
parsimony reconciliations” and “Reconciliation graphs and traversals”. -/
theorem zero_cost_traversal_surplus :
    ∃ (species gene : BinaryTree Unit) (leafMap : List Bool → List Bool) (h : ℕ),
      let rs := minimumCost (0 : ℕ) 0 0 (reconciliations species gene leafMap)
      let es := graphEvents rs
      let starts := sourceMappings leafMap rs
      let maps := (rs.map Prod.fst).toFinset
      let encoded := (rs.map fun r => r.2.toFinset).toFinset
      let walked := ((starts.flatMap (traversals es h)).map List.toFinset).toFinset
      starts.all (exhausts es h) = true ∧ maps.card = 15 ∧ encoded.card = 15 ∧
        walked.card = 17 ∧ encoded ⊆ walked ∧ (walked \ encoded).card = 2 ∧
        ¬ Nonempty (↥maps ≃ ↥walked) := by
  refine ⟨cherry, paired, leafSpecies, 4, ?_⟩
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨e⟩
  have eq := Fintype.card_congr e
  simp only [Fintype.card_coe] at eq
  revert eq
  decide

end DTLReconciliation
