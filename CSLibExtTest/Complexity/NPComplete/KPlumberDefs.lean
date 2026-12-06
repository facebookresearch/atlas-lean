/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KPlumberDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.KPlumber

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : KPlumberInstance) :
    kPlumberDec (bitEncode i) = true ↔ WellFormed i ∧ KPlumberFeasible i := by
  simp [kPlumberDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := KPlumberInstance

/-- A `1 × 2` grid of two tiles that each carry one pipe end on the north side. -/
private abbrev yes : KPlumberInstance :=
  (1, 2, [(true, false, false, false), (true, false, false, false)])

/-- A `1 × 1` grid whose tile carries one pipe end. -/
private abbrev no : KPlumberInstance := (1, 1, [(true, false, false, false)])

/-- A quarter turn clockwise moves the north pipe end to the east side. -/
example : rotatedSide (true, false, false, false) 1 1 = true ∧
    rotatedSide (true, false, false, false) 1 0 = false := by decide

/-- Turning the first tile by one quarter (pipe to the east) and the second by three (pipe to the
west) joins the two pipe ends. -/
private theorem yes_feasible : KPlumberFeasible yes :=
  ⟨fun _ c => if c = 0 then 1 else 3, fun r hr c hc => by
    obtain rfl : r = 0 := by change r < 1 at hr; omega
    change c < 2 at hc
    interval_cases c <;> decide⟩

/-- The decision problem accepts `yes`. -/
example : kPlumberDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, yes_feasible⟩

/-- Unturned, the two north pipe ends of `yes` face the outside of the grid. -/
example : ¬ Solves yes fun _ _ => 0 := fun h => absurd (h 0 (by decide) 0 (by decide)) (by decide)

/-- Every side of the single cell faces the outside, so its pipe end stays open however it is
turned. -/
private theorem no_infeasible : ¬ KPlumberFeasible no := by
  rintro ⟨rot, h⟩
  obtain ⟨h0, h1, h2, h3⟩ := h 0 (by decide) 0 (by decide)
  have e0 : rotatedSide (tileAt no 0 0) (rot 0 0) 0 = false :=
    Bool.eq_false_iff.2 fun hc => absurd (h0 hc).1 (lt_irrefl 0)
  have e1 : rotatedSide (tileAt no 0 0) (rot 0 0) 1 = false :=
    Bool.eq_false_iff.2 fun hc => absurd (h1 hc).1 (by decide)
  have e2 : rotatedSide (tileAt no 0 0) (rot 0 0) 2 = false :=
    Bool.eq_false_iff.2 fun hc => absurd (h2 hc).1 (by decide)
  have e3 : rotatedSide (tileAt no 0 0) (rot 0 0) 3 = false :=
    Bool.eq_false_iff.2 fun hc => absurd (h3 hc).1 (lt_irrefl 0)
  generalize rot 0 0 = k at e0 e1 e2 e3
  revert e0 e1 e2 e3
  revert k
  decide

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ kPlumberDec (bitEncode no) = false :=
  ⟨by unfold WellFormed; decide, by simp [kPlumberDec, bitDecode_bitEncode, no_infeasible]⟩

/-- A missing tile reads as a tile without pipe ends: `1 × 2` with one listed blank tile is
solved without turning, but it lists one tile, not two, and is malformed. -/
example : KPlumberFeasible ((1, 2, [(false, false, false, false)]) : Inst) ∧
    kPlumberDec (bitEncode ((1, 2, [(false, false, false, false)]) : Inst)) = false := by
  have hw : ¬ WellFormed ((1, 2, [(false, false, false, false)]) : Inst) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ _ => 0, fun r hr c hc => ?_⟩, by simp [kPlumberDec, bitDecode_bitEncode, hw]⟩
  obtain rfl : r = 0 := by change r < 1 at hr; omega
  change c < 2 at hc
  interval_cases c <;> decide

/-- A grid without rows is malformed, although nothing is left to solve. -/
example : KPlumberFeasible ((0, 3, []) : Inst) ∧ ¬ WellFormed ((0, 3, []) : Inst) :=
  ⟨⟨fun _ _ => 0, fun r hr => absurd hr (Nat.not_lt_zero r)⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : kPlumberDec [true] = false := by
  have h : bitDecode (α := KPlumberInstance) [true] = none := rfl
  simp [kPlumberDec, h]

end MetaMathlibExt.Complexity.NPComplete.KPlumber
