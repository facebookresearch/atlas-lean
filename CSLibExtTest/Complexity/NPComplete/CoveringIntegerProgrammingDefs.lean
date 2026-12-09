/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CoveringIntegerProgrammingDefs
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.CoveringIntegerProgramming

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- One variable, the covering row `a x ≥ 1` with coefficient `a`, unit cost, bound `1`. -/
private abbrev row (a : ℕ × ℕ) : CoveringIntegerProgrammingInstance :=
  (1, [([a], (1, 1))], [(1, 1)], 1)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : CoveringIntegerProgrammingInstance) :
    coveringIntegerProgrammingDec (bitEncode i) = true ↔
      WellFormed i ∧ CoveringIntegerProgrammingFeasible i := by
  simp [coveringIntegerProgrammingDec, bitDecode_bitEncode]

/-- A rational is a pair `(numerator, denominator)`, and a zero denominator reads as `0`. -/
example : toRat (1, 2) = 1 / 2 ∧ toRat (3, 0) = 0 := by
  constructor <;> norm_num [toRat]

/-- With coefficient `1`, the point `x = 1` covers the row at cost `1`. -/
private theorem unit_feasible : CoveringIntegerProgrammingFeasible (row (1, 1)) :=
  ⟨[1], rfl, by simp [dot, toRat], by norm_num [dot, toRat]⟩

/-- The decision problem accepts the unit row. -/
example : coveringIntegerProgrammingDec (bitEncode (row (1, 1))) = true := by
  have hw : WellFormed (row (1, 1)) := by unfold WellFormed InUnit; decide
  simp [coveringIntegerProgrammingDec, bitDecode_bitEncode, hw, unit_feasible]

/-- With coefficient `1 / 2` covering needs `x ≥ 2`, which costs more than `1`. -/
private theorem half_infeasible : ¬ CoveringIntegerProgrammingFeasible (row (1, 2)) := by
  rintro ⟨x, hlen, hrow, hcost⟩
  match x, hlen with
  | [k], _ =>
    have h := hrow _ (List.mem_singleton_self _)
    simp [dot, toRat] at h hcost
    have hk : (k : ℚ) ≤ 1 := by exact_mod_cast hcost
    linarith

/-- The decision problem rejects the well-formed half row. -/
example : WellFormed (row (1, 2)) ∧ coveringIntegerProgrammingDec (bitEncode (row (1, 2))) =
    false := by
  refine ⟨by unfold WellFormed InUnit; decide, ?_⟩
  simp [coveringIntegerProgrammingDec, bitDecode_bitEncode, half_infeasible]

/-- A coefficient above `1` still lets `x = 1` cover the row. -/
private theorem big_feasible : CoveringIntegerProgrammingFeasible (row (2, 1)) :=
  ⟨[1], rfl, by norm_num [dot, toRat], by norm_num [dot, toRat]⟩

/-- Well-formedness keeps coefficients in `[0, 1]`, so the decision problem rejects it. -/
example : ¬ WellFormed (row (2, 1)) ∧ coveringIntegerProgrammingDec (bitEncode (row (2, 1))) =
    false := by
  have hw : ¬ WellFormed (row (2, 1)) := by unfold WellFormed InUnit; decide
  exact ⟨hw, by simp [coveringIntegerProgrammingDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a right-hand side below `1`, a cost with denominator `0`, and the bound `0`. -/
example : ¬ WellFormed ((1, [([(1, 1)], (1, 2))], [(1, 1)], 1) :
      CoveringIntegerProgrammingInstance) ∧
    ¬ WellFormed ((1, [([(1, 1)], (1, 1))], [(1, 0)], 1) : CoveringIntegerProgrammingInstance) ∧
    ¬ WellFormed ((1, [([(1, 1)], (1, 1))], [(1, 1)], 0) : CoveringIntegerProgrammingInstance) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold WellFormed InUnit; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : coveringIntegerProgrammingDec [true] = false := by
  have h : bitDecode (α := CoveringIntegerProgrammingInstance) [true] = none := rfl
  simp [coveringIntegerProgrammingDec, h]

end MetaMathlibExt.Complexity.NPComplete.CoveringIntegerProgramming
