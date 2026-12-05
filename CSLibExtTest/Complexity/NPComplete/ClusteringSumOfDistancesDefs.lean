/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ClusteringSumOfDistancesDefs

namespace MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDistances

open MetaMathlibExt.Complexity.NPComplete.Clustering (ClusteringInstance ClusteringFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ClusteringInstance) :
    clusteringSumOfDistancesDec (bitEncode i) = true ↔
      Clustering.WellFormed i ∧ ClusteringSumOfDistancesFeasible i := by
  simp [clusteringSumOfDistancesDec, bitDecode_bitEncode]

/-- Two points at distance `1` in one cluster, with bound `B`. -/
private abbrev pair (B : ℕ) : ClusteringInstance := ([[0, 1], [1, 0]], 1, B)

/-- Ordered pairs count both ways: one cluster of two points at distance `1` costs `2`. -/
private theorem pair2_feasible : ClusteringSumOfDistancesFeasible (pair 2) :=
  ⟨fun _ => 0, by decide, by unfold Clustering.distance; decide⟩

/-- The decision problem accepts the pair with bound `2`. -/
example : clusteringSumOfDistancesDec (bitEncode (pair 2)) = true := by
  have hw : Clustering.WellFormed (pair 2) := by
    unfold Clustering.WellFormed Clustering.distance; decide
  simp [clusteringSumOfDistancesDec, bitDecode_bitEncode, hw, pair2_feasible]

/-- With bound `1` the double count `2` is too much, though each distance is within `1`. -/
private theorem pair1_infeasible : ¬ ClusteringSumOfDistancesFeasible (pair 1) := by
  unfold ClusteringSumOfDistancesFeasible Clustering.distance
  decide

/-- The decision problem rejects the well-formed pair with bound `1`, which `Clustering`
accepts. -/
example : ClusteringFeasible (pair 1) ∧ Clustering.WellFormed (pair 1) ∧
    clusteringSumOfDistancesDec (bitEncode (pair 1)) = false := by
  refine ⟨⟨fun _ => 0, by decide, by unfold Clustering.distance; decide⟩,
    by unfold Clustering.WellFormed Clustering.distance; decide, ?_⟩
  simp [clusteringSumOfDistancesDec, bitDecode_bitEncode, pair1_infeasible]

/-- An asymmetric matrix in singleton clusters costs `0`, but it is malformed. -/
example : ClusteringSumOfDistancesFeasible (([[0, 1], [2, 0]], 2, 1) : ClusteringInstance) ∧
    ¬ Clustering.WellFormed (([[0, 1], [2, 0]], 2, 1) : ClusteringInstance) :=
  ⟨⟨fun x => ⟨x, x.2⟩, by decide, by unfold Clustering.distance; decide⟩,
    by unfold Clustering.WellFormed Clustering.distance; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : clusteringSumOfDistancesDec [true] = false := by
  have h : bitDecode (α := ClusteringInstance) [true] = none := rfl
  simp [clusteringSumOfDistancesDec, h]

end MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDistances
