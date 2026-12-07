/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OptimalBlocksWorldPlanningDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.OptimalBlocksWorldPlanning

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : OptimalBlocksWorldPlanningInstance) :
    optimalBlocksWorldPlanningDec (bitEncode i) = true ↔ WellFormed i ∧ OptimalBlocksWorldPlanningFeasible i := by
  simp [optimalBlocksWorldPlanningDec, bitDecode_bitEncode]

/-- A configuration is acyclic when some ranking of the blocks increases along "sits on". -/
private theorem acyclic_of_rank {n : ℕ} (l : List ℕ) (r : Fin n → ℕ)
    (h : ∀ x y, decodeState n l x = some y → r x < r y) (b : Fin n) :
    ¬ Relation.TransGen (fun x y => decodeState n l x = some y) b b := by
  intro hb
  have key : ∀ a c, Relation.TransGen (fun x y => decodeState n l x = some y) a c → r a < r c := by
    intro a c hac
    induction hac with
    | single h' => exact h _ _ h'
    | tail _ h' ih => exact ih.trans (h _ _ h')
  exact lt_irrefl _ (key b b hb)

/-- Block `0` on block `1`, block `1` on the table. -/
private abbrev up : List ℕ := [2, 0]

/-- Block `1` on block `0`, block `0` on the table. -/
private abbrev down : List ℕ := [0, 1]

/-- `up` is a configuration of two blocks. -/
private theorem up_config : IsConfiguration 2 up :=
  ⟨rfl, by decide, by decide, acyclic_of_rank up (fun x => x) (by decide)⟩

/-- `down` is a configuration of two blocks. -/
private theorem down_config : IsConfiguration 2 down :=
  ⟨rfl, by decide, by decide, acyclic_of_rank down (fun x => 1 - x) (by decide)⟩

/-- A single move changes where one block sits, but `up` and `down` differ for both blocks. -/
private theorem swap_not_feasible : ¬ OptimalBlocksWorldPlanningFeasible (up, down, 1) := by
  rintro ⟨ps, hlen, hchain, hlast⟩
  match ps, hlen with
  | [], _ => exact absurd hlast (by decide)
  | [s], _ =>
    simp only [List.getLast_cons, List.getLast_singleton, ne_eq, not_false_eq_true,
      reduceCtorEq] at hlast
    obtain ⟨b, -, hmove⟩ := List.isChain_pair.1 hchain
    have h0 : s ⟨0, by decide⟩ = none := by rw [hlast]; rfl
    have h1 : s ⟨1, by decide⟩ = some ⟨0, by decide⟩ := by rw [hlast]; rfl
    fin_cases b
    · rcases hmove with ⟨-, rfl⟩ | ⟨d, -, -, rfl⟩ <;>
        exact absurd h1 (by simp [Function.update, decodeState])
    · rcases hmove with ⟨-, rfl⟩ | ⟨d, -, -, rfl⟩ <;>
        exact absurd h0 (by simp [Function.update, decodeState])

/-- The decision problem accepts one block on the table with the same goal and bound `1`: the
empty plan works. -/
example : optimalBlocksWorldPlanningDec
    (bitEncode (([0], [0], 1) : OptimalBlocksWorldPlanningInstance)) = true := by
  have hc : IsConfiguration 1 [0] := ⟨rfl, by decide, by decide,
    acyclic_of_rank [0] (fun _ => 0) (by decide)⟩
  exact (dec_bitEncode _).2 ⟨⟨hc, hc, by decide⟩, [], by simp, by simp, rfl⟩

/-- It rejects swapping two stacked blocks in one move, a well-formed instance that needs two
moves. -/
example : WellFormed (up, down, 1) ∧ optimalBlocksWorldPlanningDec (bitEncode
    ((up, down, 1) : OptimalBlocksWorldPlanningInstance)) = false :=
  ⟨⟨up_config, down_config, by decide⟩, by
    simp [optimalBlocksWorldPlanningDec, bitDecode_bitEncode, swap_not_feasible]⟩

/-- It rejects the bound `0`: the empty plan already reaches the goal, and only the requirement
`0 < L` rejects it. -/
example : OptimalBlocksWorldPlanningFeasible (([0], [0], 0) : OptimalBlocksWorldPlanningInstance) ∧
    optimalBlocksWorldPlanningDec
      (bitEncode (([0], [0], 0) : OptimalBlocksWorldPlanningInstance)) = false := by
  have hw : ¬ WellFormed (([0], [0], 0) : OptimalBlocksWorldPlanningInstance) := fun h =>
    absurd h.2.2 (by decide)
  exact ⟨⟨[], by simp, by simp, rfl⟩, by
    simp [optimalBlocksWorldPlanningDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a block sitting on itself. -/
example : ¬ WellFormed (([1], [0], 1) : OptimalBlocksWorldPlanningInstance) := fun h =>
  h.1.2.2.2 ⟨0, by decide⟩ (Relation.TransGen.single rfl)

/-- A lone continuation bit is a truncated instance encoding. -/
example : optimalBlocksWorldPlanningDec [true] = false := by
  have h : bitDecode (α := OptimalBlocksWorldPlanningInstance) [true] = none := rfl
  simp [optimalBlocksWorldPlanningDec, h]

end MetaMathlibExt.Complexity.NPComplete.OptimalBlocksWorldPlanning
