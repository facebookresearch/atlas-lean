/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ClusteringDefs

namespace MetaMathlibExt.Complexity.NPComplete.Clustering

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ClusteringInstance) :
    clusteringDec (bitEncode i) = true ↔ WellFormed i ∧ ClusteringFeasible i := by
  simp [clusteringDec, bitDecode_bitEncode]

/-- Two points at distance `1`, with `K` clusters and diameter bound `B`. -/
private abbrev pair (K B : ℕ) : ClusteringInstance := ([[0, 1], [1, 0]], K, B)

/-- `distance` reads the matrix and defaults to `0` off it. -/
example : distance (pair 1 1) 0 1 = 1 ∧ distance (pair 1 1) 0 5 = 0 := by decide

/-- One cluster holds both points when the bound is `1`. -/
private theorem pair11_feasible : ClusteringFeasible (pair 1 1) :=
  ⟨fun _ => 0, by decide, by decide⟩

/-- The decision problem accepts both points in one cluster with bound `1`. -/
example : clusteringDec (bitEncode (pair 1 1)) = true := by
  have hw : WellFormed (pair 1 1) := by unfold WellFormed distance; decide
  simp [clusteringDec, bitDecode_bitEncode, hw, pair11_feasible]

/-- Every cluster must be used: three clusters cannot be filled by two points. -/
private theorem pair3_infeasible : ¬ ClusteringFeasible (pair 3 5) := by
  rintro ⟨c, hc, -⟩
  have := Fintype.card_le_of_surjective c hc
  simp at this

/-- The decision problem rejects the well-formed request for three clusters. -/
example : WellFormed (pair 3 5) ∧ clusteringDec (bitEncode (pair 3 5)) = false := by
  refine ⟨by unfold WellFormed distance; decide, ?_⟩
  simp [clusteringDec, bitDecode_bitEncode, pair3_infeasible]

/-- Two points at distance `2` do not fit one cluster of diameter `1`. -/
private theorem far_infeasible : ¬ ClusteringFeasible (([[0, 2], [2, 0]], 1, 1) :
    ClusteringInstance) := by
  unfold ClusteringFeasible distance
  decide

/-- The decision problem rejects the well-formed far pair in one cluster. -/
example : WellFormed (([[0, 2], [2, 0]], 1, 1) : ClusteringInstance) ∧
    clusteringDec (bitEncode (([[0, 2], [2, 0]], 1, 1) : ClusteringInstance)) = false := by
  refine ⟨by unfold WellFormed distance; decide, ?_⟩
  simp [clusteringDec, bitDecode_bitEncode, far_infeasible]

/-- An asymmetric matrix is feasible with one point per cluster, but well-formedness requires
symmetry, so the decision problem rejects it. -/
example : ClusteringFeasible (([[0, 1], [2, 0]], 2, 1) : ClusteringInstance) ∧
    ¬ WellFormed (([[0, 1], [2, 0]], 2, 1) : ClusteringInstance) ∧
    clusteringDec (bitEncode (([[0, 1], [2, 0]], 2, 1) : ClusteringInstance)) = false := by
  have hw : ¬ WellFormed (([[0, 1], [2, 0]], 2, 1) : ClusteringInstance) := by
    unfold WellFormed distance; decide
  exact ⟨⟨fun x => ⟨x, x.2⟩, by decide, by decide⟩, hw,
    by simp [clusteringDec, bitDecode_bitEncode, hw]⟩

/-- Bound `0` is feasible with singleton clusters, but well-formedness requires a positive
bound. -/
example : ClusteringFeasible (pair 2 0) ∧ ¬ WellFormed (pair 2 0) :=
  ⟨⟨fun x => ⟨x, x.2⟩, by decide, by decide⟩, by unfold WellFormed distance; decide⟩

/-- Malformed: a nonzero diagonal, a ragged row, and zero clusters. -/
example : ¬ WellFormed (([[1]], 1, 1) : ClusteringInstance) ∧
    ¬ WellFormed (([[0, 1], [1]], 1, 1) : ClusteringInstance) ∧
    ¬ WellFormed (pair 0 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold WellFormed distance; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : clusteringDec [true] = false := by
  have h : bitDecode (α := ClusteringInstance) [true] = none := rfl
  simp [clusteringDec, h]

end MetaMathlibExt.Complexity.NPComplete.Clustering
