/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.GameTheory.GraphInfluenceModels

namespace MathlibExtTest.GameTheory.GraphInfluenceModels

open MathlibExt.GameTheory.GraphInfluenceModels
open scoped BigOperators

private def oneEdge : Digraph Bool := ⟨fun u v => u = false ∧ v = true⟩

private theorem incoming_true : incoming oneEdge true = {false} := by
  ext u
  simp [oneEdge]

private theorem incoming_false : incoming oneEdge false = ∅ := by
  ext u
  simp [oneEdge]

private noncomputable def halfWeight : LinearThresholdModel oneEdge where
  weight _ _ := 1 / 2
  weight_nonneg _ _ := by norm_num
  sum_le_one v := by
    cases v <;> norm_num [incoming_true, incoming_false]

/-- The edge's weight is included when the source is active, and a tie activates the target. -/
example : true ∈ thresholdRound oneEdge halfWeight.toGeneral (fun _ => 1 / 2) {false} := by
  apply mem_thresholdRound.mpr
  right
  norm_num [LinearThresholdModel.toGeneral, halfWeight, incoming_true]

/-- Reversing the seed and target does not reverse the directed edge. -/
example : false ∉ thresholdRound oneEdge halfWeight.toGeneral (fun _ => 1 / 2) {true} := by
  rw [mem_thresholdRound]
  norm_num [LinearThresholdModel.toGeneral, halfWeight, incoming_false]

private def certain : CascadeModel Bool :=
  independentCascade (fun _ _ => 1) (fun _ _ => ⟨zero_le_one, le_rfl⟩)

private noncomputable def trialOrder : TrialOrder Bool where
  choose _ h := Classical.choose h
  choose_mem _ h := Classical.choose_spec h

private def seeded : CascadeState Bool := ⟨{false}, ∅⟩

private theorem onlyTrial : availableTrials oneEdge seeded = {(false, true)} := by
  classical
  ext ⟨u, v⟩
  simp [availableTrials, oneEdge, seeded]

private theorem chosenTrial (h : (availableTrials oneEdge seeded).Nonempty) :
    trialOrder.choose (availableTrials oneEdge seeded) h = (false, true) := by
  apply Finset.mem_singleton.mp
  exact Eq.mp (congrArg (fun s => trialOrder.choose (availableTrials oneEdge seeded) h ∈ s)
    onlyTrial) (trialOrder.choose_mem _ h)

/-- An eligible successful trial activates exactly its target and records the ordered pair. -/
example : cascadeStep oneEdge certain trialOrder (fun _ => 0) seeded =
    ⟨{true, false}, {(false, true)}⟩ := by
  have h : (availableTrials oneEdge seeded).Nonempty := by simp [onlyTrial]
  rw [cascadeStep, dite_eq_left h, chosenTrial h]
  simp [certain, independentCascade, seeded]

private def impossible : CascadeModel Bool :=
  independentCascade (fun _ _ => 0) (fun _ _ => ⟨le_rfl, zero_le_one⟩)

/-- A zero-probability trial at sample zero fails and is still recorded. -/
example : cascadeStep oneEdge impossible trialOrder (fun _ => 0) seeded =
    ⟨{false}, {(false, true)}⟩ := by
  have h : (availableTrials oneEdge seeded).Nonempty := by simp [onlyTrial]
  rw [cascadeStep, dite_eq_left h, chosenTrial h]
  simp [impossible, independentCascade, seeded]

private def changingChance : CascadeModel Bool where
  chance u _ past := if u = false ∧ true ∈ past then 1 else 0
  chance_unit u v past := by split <;> simp

/-- The history-dependent failure law distinguishes two orders with exactly the same sources. -/
example : changingChance.failureProbability false [false, true] ∅ ≠
    changingChance.failureProbability false [true, false] ∅ := by
  norm_num [CascadeModel.failureProbability, changingChance]

/-- Two initially active vertices give influence two, not a probability or a count of trials. -/
example : thresholdInfluence oneEdge halfWeight.toGeneral Finset.univ = 2 := by
  rw [thresholdInfluence_univ, Fintype.card_bool]
  rfl

end MathlibExtTest.GameTheory.GraphInfluenceModels
