/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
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
private theorem certain_step : cascadeStep oneEdge certain trialOrder (fun _ => 0) seeded =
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

/-- A certain single-edge trial activates the target by the end of the cascade. -/
example : (cascadeFinal oneEdge certain trialOrder {false} (fun _ => 0)).active = Finset.univ := by
  let f := cascadeStep oneEdge certain trialOrder (fun _ => 0)
  let done : CascadeState Bool := ⟨{true, false}, {(false, true)}⟩
  have hfull : done.active = Finset.univ := by
    ext b
    cases b <;> simp [done]
  have hstop : f done = done :=
    cascadeStep_of_no_trials _ _ _ _ _ (by
      rw [availableTrials_eq_empty_of_active_eq_univ oneEdge done hfull]
      simp)
  have hstep : f seeded = done := certain_step
  unfold cascadeFinal
  rw [Fintype.card_prod, Fintype.card_bool]
  change (f^[3 + 1] seeded).active = Finset.univ
  rw [Function.iterate_succ_apply, hstep, Function.iterate_fixed hstop, hfull]

/-- A cascade with every vertex seeded has expected final active count two. -/
example : cascadeInfluence oneEdge certain trialOrder Finset.univ = 2 := by
  rw [cascadeInfluence_univ, Fintype.card_bool]
  rfl

private def hops : Digraph (Fin 3) := ⟨fun u v => u.val + 1 = v.val⟩

private theorem hops_in_zero : incoming hops 0 = ∅ := by
  ext u
  fin_cases u <;> norm_num [hops]

private theorem hops_in_one : incoming hops 1 = {0} := by
  ext u
  fin_cases u <;> norm_num [hops]

private theorem hops_in_two : incoming hops 2 = {1} := by
  ext u
  fin_cases u <;> norm_num [hops]

private noncomputable def hopModel : GeneralThresholdModel (Fin 3) where
  score _ s := if s.Nonempty then 1 else 0
  mono_score _ s t h := by
    by_cases hs : s.Nonempty
    · have ht := hs.mono h
      simp [hs, ht]
    · by_cases ht : t.Nonempty <;> simp [hs, ht]
  score_empty _ := by simp
  score_unit _ s := by split <;> norm_num

private theorem firstHop : thresholdRound hops hopModel (fun _ => 1 / 2) {0} = {0, 1} := by
  ext v
  fin_cases v <;> rw [mem_thresholdRound] <;>
    norm_num [hopModel, hops_in_zero, hops_in_one, hops_in_two]

private theorem secondHop : thresholdRound hops hopModel (fun _ => 1 / 2) {0, 1} = Finset.univ := by
  ext v
  fin_cases v <;> rw [mem_thresholdRound] <;>
    norm_num [hopModel, hops_in_zero, hops_in_one, hops_in_two]

private theorem hopStop : thresholdRound hops hopModel (fun _ => 1 / 2) Finset.univ = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => mem_thresholdRound.mpr (Or.inl (Finset.mem_univ _))

/-- At distance two the last vertex is absent after the first round but present at the end. -/
example : (2 : Fin 3) ∉ thresholdRound hops hopModel (fun _ => 1 / 2) {0} ∧
    (2 : Fin 3) ∈ thresholdFinal hops hopModel {0} (fun _ => 1 / 2) := by
  constructor
  · rw [firstHop]
    decide
  · simp only [thresholdFinal, Fintype.card_fin, Function.iterate_succ_apply',
      Function.iterate_zero_apply, firstHop, secondHop, hopStop, Finset.mem_univ]

private def twoIncoming : Digraph (Fin 3) := ⟨fun u v => (u = 0 ∨ u = 1) ∧ v = 2⟩

private def dependentChance : CascadeModel (Fin 3) where
  chance u _ past := if u = 0 ∧ 1 ∈ past then 1 else 0
  chance_unit _ _ _ := by split <;> simp

/-- The orders `[0, 1]` and `[1, 0]` of the actual in-neighbors at `2` have different
all-failure probabilities. -/
example : ¬ dependentChance.IsOrderIndependent twoIncoming := by
  intro h
  have edges : ∀ u ∈ ([0, 1] : List (Fin 3)), twoIncoming.Adj u 2 := by
    intro u hu
    simp [twoIncoming] at hu ⊢
    exact hu
  have perm : ([0, 1] : List (Fin 3)).Perm [1, 0] := List.Perm.swap 1 0 []
  have he := h 2 [0, 1] [1, 0] (by decide) edges perm
  norm_num [CascadeModel.failureProbability, dependentChance] at he

end MathlibExtTest.GameTheory.GraphInfluenceModels
