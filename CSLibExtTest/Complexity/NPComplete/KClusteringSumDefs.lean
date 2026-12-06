/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KClusteringSumDefs

namespace MetaMathlibExt.Complexity.NPComplete.KClusteringSum

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : Clustering.ClusteringInstance) :
    kClusteringSumDec (bitEncode i) = true ↔
      WellFormed i ∧ ClusteringSumOfDistances.ClusteringSumOfDistancesFeasible i := by
  simp [kClusteringSumDec, bitDecode_bitEncode]

open ClusteringSumOfDistances (ClusteringSumOfDistancesFeasible)

/-- Two points at distance `1` in one cluster, with bound `B`. -/
private abbrev pair (B : ℕ) : Clustering.ClusteringInstance := ([[0, 1], [1, 0]], 1, B)

/-- Two distinct points at distance `0`, one cluster, bound `1`. -/
private abbrev zeroPair : Clustering.ClusteringInstance := ([[0, 0], [0, 0]], 1, 1)

/-- Three points with `d(0, 2) = 3 > d(0, 1) + d(1, 2) = 2`, three clusters, bound `1`. -/
private abbrev noTriangle : Clustering.ClusteringInstance :=
  ([[0, 1, 3], [1, 0, 1], [3, 1, 0]], 3, 1)

/-- One cluster of two points at distance `1` costs `2`, counting both ordered pairs. -/
private theorem pair2_feasible : ClusteringSumOfDistancesFeasible (pair 2) :=
  ⟨fun _ => 0, by decide, by unfold Clustering.distance; decide⟩

/-- The pair with bound `2` is well formed: a metric with zero exactly on the diagonal. -/
private theorem pair2_wellFormed : WellFormed (pair 2) := by
  unfold WellFormed Clustering.WellFormed Clustering.distance; decide

/-- The pair with bound `1` is well formed too. -/
private theorem pair1_wellFormed : WellFormed (pair 1) := by
  unfold WellFormed Clustering.WellFormed Clustering.distance; decide

/-- The decision problem accepts the pair with bound `2`. -/
example : kClusteringSumDec (bitEncode (pair 2)) = true := by
  simp [kClusteringSumDec, bitDecode_bitEncode, pair2_wellFormed, pair2_feasible]

/-- With bound `1` the cost `2` of the only one-cluster assignment is too much. -/
private theorem pair1_infeasible : ¬ ClusteringSumOfDistancesFeasible (pair 1) := by
  unfold ClusteringSumOfDistancesFeasible Clustering.distance
  decide

/-- The decision problem rejects the well-formed pair with bound `1`. -/
example : WellFormed (pair 1) ∧ kClusteringSumDec (bitEncode (pair 1)) = false :=
  ⟨pair1_wellFormed,
    by simp [kClusteringSumDec, bitDecode_bitEncode, pair1_infeasible]⟩

/-- Malformed: two distinct points at distance `0`. The parent's conditions and the feasibility
predicate accept the instance, and the parent problem accepts it; this problem rejects it. -/
example : Clustering.WellFormed zeroPair ∧ ClusteringSumOfDistancesFeasible zeroPair ∧
    ClusteringSumOfDistances.clusteringSumOfDistancesDec (bitEncode zeroPair) = true ∧
    kClusteringSumDec (bitEncode zeroPair) = false := by
  have hp : Clustering.WellFormed zeroPair := by
    unfold Clustering.WellFormed Clustering.distance; decide
  have hf : ClusteringSumOfDistancesFeasible zeroPair :=
    ⟨fun _ => 0, by decide, by unfold Clustering.distance; decide⟩
  have hw : ¬ WellFormed zeroPair := fun h => absurd ((h.2.1 0 (by decide) 1 (by decide)).1
    (by unfold Clustering.distance; decide)) (by decide)
  refine ⟨hp, hf, ?_, ?_⟩
  · simp [ClusteringSumOfDistances.clusteringSumOfDistancesDec, bitDecode_bitEncode, hp, hf]
  · simp [kClusteringSumDec, bitDecode_bitEncode, hw]

/-- Malformed: the triangle inequality fails at `(0, 1, 2)`. Singleton clusters cost `0`, so the
feasibility predicate and the parent's conditions accept the instance; this problem rejects it. -/
example : Clustering.WellFormed noTriangle ∧ ClusteringSumOfDistancesFeasible noTriangle ∧
    kClusteringSumDec (bitEncode noTriangle) = false := by
  have hp : Clustering.WellFormed noTriangle := by
    unfold Clustering.WellFormed Clustering.distance; decide
  have hf : ClusteringSumOfDistancesFeasible noTriangle :=
    ⟨fun x => ⟨x, x.2⟩, by decide, by unfold Clustering.distance; decide⟩
  have hw : ¬ WellFormed noTriangle := fun h => absurd
    (h.2.2 0 (by decide) 1 (by decide) 2 (by decide)) (by unfold Clustering.distance; decide)
  exact ⟨hp, hf, by simp [kClusteringSumDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : kClusteringSumDec [true] = false := by
  have h : bitDecode (α := Clustering.ClusteringInstance) [true] = none := rfl
  simp [kClusteringSumDec, h]

end MetaMathlibExt.Complexity.NPComplete.KClusteringSum
