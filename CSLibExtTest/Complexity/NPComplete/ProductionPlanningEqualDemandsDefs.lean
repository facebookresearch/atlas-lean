/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ProductionPlanningEqualDemandsDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.ProductionPlanningEqualDemands

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.ProductionPlanning

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ProductionPlanningInstance) :
    productionPlanningEqualDemandsDec (bitEncode i) = true ↔
      RestrictedWellFormed i ∧ ProductionPlanningFeasible i := by
  simp [productionPlanningEqualDemandsDec, bitDecode_bitEncode]

/-- Two periods, each with demand `1`, capacity `1`, set-up cost `1`, production cost `1` and no
inventory cost; bound `B`. -/
private abbrev two (B : ℕ) : ProductionPlanningInstance :=
  (2, [(1, 1, 1, 1, 0), (1, 1, 1, 1, 0)], B)

private theorem two_wellFormed (B : ℕ) (hB : 0 < B) : RestrictedWellFormed (two B) :=
  ⟨⟨Nat.two_pos, rfl, hB⟩, by simp, by simp⟩

/-- One unit in each period: production `2` plus two set-ups `2`. -/
private theorem two_four : ProductionPlanningFeasible (two 4) :=
  ⟨![1, 1], by decide, by unfold inventory; decide, by unfold inventory; decide⟩

/-- The capacity `1` forces one unit in each period, which costs `4`. -/
private theorem two_three : ¬ ProductionPlanningFeasible (two 3) := by
  rintro ⟨x, hc, hI, hB⟩
  have c0 := hc 0
  have c1 := hc 1
  change x 0 ≤ 1 at c0
  change x 1 ≤ 1 at c1
  obtain ⟨a, ha, b, hb, rfl⟩ : ∃ a ≤ 1, ∃ b ≤ 1, x = ![a, b] :=
    ⟨x 0, c0, x 1, c1, funext fun k => by fin_cases k <;> rfl⟩
  interval_cases a <;> interval_cases b <;> revert hI hB <;> unfold inventory <;> decide

/-- The decision problem accepts `two 4`. -/
example : productionPlanningEqualDemandsDec (bitEncode (two 4)) = true :=
  (dec_bitEncode _).2 ⟨two_wellFormed 4 (by decide), two_four⟩

/-- It rejects the well-formed instance `two 3`. -/
example : RestrictedWellFormed (two 3) ∧
    productionPlanningEqualDemandsDec (bitEncode (two 3)) = false := by
  refine ⟨two_wellFormed 3 (by decide), ?_⟩
  simp [productionPlanningEqualDemandsDec, bitDecode_bitEncode, two_three]

/-- Malformed: an inventory cost `1`, though the one period is met at cost `2`. -/
example : ProductionPlanningFeasible ((1, [(1, 1, 1, 1, 1)], 2) : ProductionPlanningInstance) ∧
    ¬ RestrictedWellFormed ((1, [(1, 1, 1, 1, 1)], 2) : ProductionPlanningInstance) :=
  ⟨⟨![1], by decide, by unfold inventory; decide, by unfold inventory; decide⟩,
    fun h => absurd (h.2.2 (1, 1, 1, 1, 1) (by simp)) (by decide)⟩

/-- Malformed: different demands in the two periods. -/
example : ¬ RestrictedWellFormed ((2, [(1, 1, 1, 1, 0), (2, 2, 1, 1, 0)], 9) :
    ProductionPlanningInstance) :=
  fun h => absurd (h.2.1 (1, 1, 1, 1, 0) (by simp) (2, 2, 1, 1, 0) (by simp)).1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : productionPlanningEqualDemandsDec [true] = false := by
  have h : bitDecode (α := ProductionPlanningInstance) [true] = none := rfl
  simp [productionPlanningEqualDemandsDec, h]

end MetaMathlibExt.Complexity.NPComplete.ProductionPlanningEqualDemands
