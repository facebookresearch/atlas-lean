/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ClusteringSumOfDiametersDefs

namespace MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDiameters

open MetaMathlibExt.Complexity.NPComplete.Clustering (ClusteringInstance ClusteringFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ClusteringInstance) :
    clusteringSumOfDiametersDec (bitEncode i) = true ↔
      Clustering.WellFormed i ∧ ClusteringSumOfDiametersFeasible i := by
  simp [clusteringSumOfDiametersDec, bitDecode_bitEncode]

/-- Two close pairs `{0, 1}` and `{2, 3}` at distance `1` inside and `9` across. -/
private abbrev pairs (B : ℕ) : ClusteringInstance :=
  ([[0, 1, 9, 9], [1, 0, 9, 9], [9, 9, 0, 1], [9, 9, 1, 0]], 2, B)

/-- `diameter` is the largest distance in a set, and `0` on the empty set. -/
example : diameter (pairs 2) {0, 1} = 1 ∧ diameter (pairs 2) {0, 2} = 9 ∧
    diameter (pairs 2) ∅ = 0 := by
  unfold diameter Clustering.distance; decide

/-- Splitting into the two close pairs costs `1 + 1 = 2`. -/
private theorem pairs2_feasible : ClusteringSumOfDiametersFeasible (pairs 2) :=
  ⟨fun x => if (x : ℕ) < 2 then 0 else 1, by decide, by
    unfold diameter Clustering.distance; decide⟩

/-- The decision problem accepts the two close pairs with bound `2`. -/
example : clusteringSumOfDiametersDec (bitEncode (pairs 2)) = true := by
  have hw : Clustering.WellFormed (pairs 2) := by
    unfold Clustering.WellFormed Clustering.distance; decide
  simp [clusteringSumOfDiametersDec, bitDecode_bitEncode, hw, pairs2_feasible]

/-- With bound `1` the diameters sum to at least `2`; the plain clustering problem, which bounds
each diameter, still accepts. -/
private theorem pairs1_infeasible : ¬ ClusteringSumOfDiametersFeasible (pairs 1) := by
  unfold ClusteringSumOfDiametersFeasible diameter Clustering.distance
  decide

/-- The decision problem rejects the well-formed pairs with bound `1`, which `Clustering`
accepts. -/
example : ClusteringFeasible (pairs 1) ∧ Clustering.WellFormed (pairs 1) ∧
    clusteringSumOfDiametersDec (bitEncode (pairs 1)) = false := by
  refine ⟨⟨fun x => if (x : ℕ) < 2 then 0 else 1, by decide, by
    unfold Clustering.distance; decide⟩,
    by unfold Clustering.WellFormed Clustering.distance; decide, ?_⟩
  simp [clusteringSumOfDiametersDec, bitDecode_bitEncode, pairs1_infeasible]

/-- Malformed: the parent's conditions apply, for example a positive bound. -/
example : ¬ Clustering.WellFormed (pairs 0) := by
  unfold Clustering.WellFormed Clustering.distance; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : clusteringSumOfDiametersDec [true] = false := by
  have h : bitDecode (α := ClusteringInstance) [true] = none := rfl
  simp [clusteringSumOfDiametersDec, h]

end MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDiameters
