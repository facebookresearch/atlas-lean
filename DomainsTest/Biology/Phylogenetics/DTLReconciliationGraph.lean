/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.DTLReconciliationGraph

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

example : cost 2 5 3 [(([], []), .fork .duplication [] []),
    (([false], []), .loss false), (([true], []), .fork .transfer [] [true])] = 10 := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
/-- With nonnegative costs there are finite rooted binary trees, a leaf map and a finite height
bound such that, at zero duplication, transfer and loss cost, there are 15 distinct optimal
mappings, 15 distinct induced event sequences, and 17 distinct traversals of their union graph.
Every path at every source is exhausted at the stated bound. Every induced sequence is a
traversal, but two traversal sequences have no preimage among the minimum-cost mappings.
Sources: counterexample derived here from Mawhorter and Libeskind-Hadas (2019), “Maximum
parsimony reconciliations” and “Reconciliation graphs and traversals”. -/
theorem zero_cost_traversal_surplus :
    ∃ (species gene : BinaryTree Unit) (leafMap : List Bool → List Bool) (h : ℕ),
      let rs := minimumCost (0 : ℕ) 0 0 (reconciliations species gene leafMap)
      let es := graphEvents rs
      let starts := sourceMappings leafMap rs
      let encoded := (rs.map Prod.snd).eraseDups
      let walked := (starts.flatMap (traversals es h)).eraseDups
      starts.all (exhausts es h) = true ∧ (rs.map Prod.fst).eraseDups.length = 15 ∧
        encoded.length = 15 ∧ walked.length = 17 ∧ encoded.all walked.contains = true ∧
        (walked.filter fun path => !encoded.contains path).length = 2 := by
  refine ⟨cherry, paired, leafSpecies, 4, ?_⟩
  decide

end DTLReconciliation
