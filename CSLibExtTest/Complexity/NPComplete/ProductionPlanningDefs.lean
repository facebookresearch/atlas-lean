/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ProductionPlanningDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.ProductionPlanning

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ProductionPlanningInstance) :
    productionPlanningDec (bitEncode i) = true ↔ WellFormed i ∧ ProductionPlanningFeasible i := by
  simp [productionPlanningDec, bitDecode_bitEncode]

/-- One period with demand `1`, capacity `1`, set-up cost `1`, production cost `1` and no
inventory cost; bound `B`. -/
private abbrev one (B : ℕ) : ProductionPlanningInstance := (1, [(1, 1, 1, 1, 0)], B)

/-- Producing the one demanded unit costs `1`, plus the set-up `1`. -/
private theorem one_two : ProductionPlanningFeasible (one 2) :=
  ⟨![1], by decide, by unfold inventory; decide, by unfold inventory; decide⟩

/-- The demand forces one unit of production, which costs `2` in all. -/
private theorem one_one : ¬ ProductionPlanningFeasible (one 1) := by
  rintro ⟨x, hc, hI, hB⟩
  have c := hc 0
  have i := hI 0
  have hx : x 0 = 1 := by
    unfold inventory at i
    simp at i
    change x 0 ≤ 1 at c
    omega
  have : x = ![1] := funext fun k => by fin_cases k; exact hx
  subst this
  revert hB
  unfold inventory
  decide

/-- Inventory carried to a later period is charged: producing `2` units in period `0` for both
periods' demand leaves `1` unit in stock. -/
example : inventory ((2, [(1, 2, 0, 0, 1), (1, 2, 0, 0, 1)], 1) : ProductionPlanningInstance)
    ![2, 0] 0 = 1 := by
  unfold inventory; decide

/-- The decision problem accepts `one 2`. -/
example : productionPlanningDec (bitEncode (one 2)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, one_two⟩

/-- It rejects the well-formed instance `one 1`. -/
example : WellFormed (one 1) ∧ productionPlanningDec (bitEncode (one 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [productionPlanningDec, bitDecode_bitEncode, one_one]

/-- Malformed: two periods claimed but one listed; producing nothing for zero demand is free. -/
example : ProductionPlanningFeasible ((2, [(0, 1, 1, 1, 1)], 1) : ProductionPlanningInstance) ∧
    ¬ WellFormed ((2, [(0, 1, 1, 1, 1)], 1) : ProductionPlanningInstance) :=
  ⟨⟨![0], by decide, by unfold inventory; decide, by unfold inventory; decide⟩,
    by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : productionPlanningDec [true] = false := by
  have h : bitDecode (α := ProductionPlanningInstance) [true] = none := rfl
  simp [productionPlanningDec, h]

end MetaMathlibExt.Complexity.NPComplete.ProductionPlanning
