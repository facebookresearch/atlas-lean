/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PairedMinCut

/-! Tests for the weighted paired-cut decision problem and the complement construction. -/

open CSLibExt.Complexity.NPComplete.PairedMinCut
open MetaMathlibExt.BitstringEncoding

namespace PairedMinCutTest

private def edge01 : WeightedEdge := (((0, true), (1, true)), 5)
private def withinPair : WeightedEdge := (((0, false), (0, true)), 3)

-- One choice selects one endpoint of each pair, not both.
example : selected (fun _ => true) (0, true) = true ∧
    selected (fun _ => true) (0, false) = false := by decide

-- The first edge can be avoided, whereas an edge within a pair always crosses.
example : cutWeight (fun _ => true) [edge01, withinPair] = 3 := by decide
example : cutWeight (fun n => n == 0) [edge01, withinPair] = 8 := by decide

private def inexpensive : Instance := (2, [edge01, withinPair], 3)

-- Minimum cost is 3. Accept a strict slack bound even though neither cut weighs 4.
example : pairedMinCutDec (bitEncode inexpensive) = true := by
  exact (pairedMinCutDec_bitEncode_iff inexpensive).mpr (by decide)

example : pairedMinCutDec (bitEncode ((2, [edge01, withinPair], 4) : Instance)) = true := by
  exact (pairedMinCutDec_bitEncode_iff _).mpr (by decide)

-- A smaller bound is rejected: this is a minimum-cost, not a maximum-cost decision.
example : pairedMinCutDec (bitEncode ((2, [edge01, withinPair], 2) : Instance)) = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  have noCut : ¬ Feasible (2, [edge01, withinPair], 2) := by decide
  exact noCut ((pairedMinCutDec_bitEncode_iff _).mp accepted).2

-- A simple graph excludes repeated endpoints, reversed duplicates, and self-loops.
example : ¬ WellFormed (2, [edge01, edge01], 5) := by decide
example : ¬ WellFormed (2, [edge01, (((1, true), (0, true)), 1)], 5) := by decide
example : ¬ WellFormed (2, [(((0, true), (0, true)), 1)], 5) := by decide

-- An endpoint with pair index equal to the number of pairs is out of range.
example : ¬ WellFormed (2, [(((0, true), (2, false)), 1)], 5) := by decide

private def path : List OrdinaryEdge := [((0, 1), 5), ((1, 2), 2)]

-- With only vertex 0 on the true side, the ordinary and lifted costs are 5 and 2.
example : ordinaryCutWeight (fun n => n == 0) path = 5 ∧
    cutWeight (fun n => n == 0) (liftEdges path) = 2 := by decide

-- In the adapter for MAXIMUM CUT, the two edges incident to vertex 0 do not cross the
-- lifted cut, and the remaining edge contributes exactly one.
private def triangle : MetaMathlibExt.Complexity.NPComplete.MaxCut.MaxCutInstance :=
  (3, [(0, 1), (0, 2), (1, 2)], 2)

example : cutWeight (fun n => n == 0) (liftMaxCutEdges triangle) = 1 := by decide

example : cutWeight (fun n => n == 0) (liftMaxCutEdges triangle) +
    ordinaryCutWeight (fun n => n == 0) [((0, 1), 1), ((0, 2), 1), ((1, 2), 1)] = 3 :=
  cutWeight_liftMaxCutEdges_add_ordinary _ triangle

end PairedMinCutTest
