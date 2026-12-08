/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CorrelationClusteringDefs

namespace MetaMathlibExt.Complexity.NPComplete.CorrelationClustering

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CorrelationClusteringInstance) :
    correlationClusteringDec (bitEncode i) = true ↔
      WellFormed i ∧ CorrelationClusteringFeasible i := by
  simp [correlationClusteringDec, bitDecode_bitEncode]

/-- Labels `0 ~ 1` and `1 ~ 2` positive, `0 ~ 2` negative, with bound `K`. -/
private abbrev mixed (K : ℕ) : CorrelationClusteringInstance :=
  ([[false, true, false], [true, false, true], [false, true, false]], K)

/-- `label` reads the matrix and defaults to `false` off it. -/
example : label (mixed 0) 0 1 = true ∧ label (mixed 0) 0 2 = false ∧
    label (mixed 0) 0 7 = false := by
  decide

/-- One cluster disagrees only on the negative pair `0 ~ 2`. -/
private theorem mixed1_feasible : CorrelationClusteringFeasible (mixed 1) :=
  ⟨fun _ => 0, by unfold disagreements label; decide⟩

/-- The decision problem accepts the mixed triangle with bound `1`. -/
example : correlationClusteringDec (bitEncode (mixed 1)) = true := by
  have hw : WellFormed (mixed 1) := by unfold WellFormed label; decide
  simp [correlationClusteringDec, bitDecode_bitEncode, hw, mixed1_feasible]

/-- Every clustering of the mixed triangle disagrees somewhere. -/
private theorem mixed0_infeasible : ¬ CorrelationClusteringFeasible (mixed 0) := by
  unfold CorrelationClusteringFeasible disagreements label
  decide

/-- The decision problem rejects the well-formed mixed triangle with bound `0`. -/
example : WellFormed (mixed 0) ∧ correlationClusteringDec (bitEncode (mixed 0)) = false := by
  refine ⟨by unfold WellFormed label; decide, ?_⟩
  simp [correlationClusteringDec, bitDecode_bitEncode, mixed0_infeasible]

/-- Only pairs `u < v` count: an asymmetric label is feasible with bound `0`, but malformed. -/
example : CorrelationClusteringFeasible (([[false, true], [false, false]], 0) :
      CorrelationClusteringInstance) ∧
    ¬ WellFormed (([[false, true], [false, false]], 0) : CorrelationClusteringInstance) :=
  ⟨⟨fun _ => 0, by unfold disagreements label; decide⟩, by unfold WellFormed label; decide⟩

/-- Malformed: a ragged matrix. -/
example : ¬ WellFormed (([[false, true], [true]], 0) : CorrelationClusteringInstance) := by
  unfold WellFormed label; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : correlationClusteringDec [true] = false := by
  have h : bitDecode (α := CorrelationClusteringInstance) [true] = none := rfl
  simp [correlationClusteringDec, h]

end MetaMathlibExt.Complexity.NPComplete.CorrelationClustering
