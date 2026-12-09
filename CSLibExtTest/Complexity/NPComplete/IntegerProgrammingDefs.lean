/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntegerProgrammingDefs

namespace MetaMathlibExt.Complexity.NPComplete.IntegerProgramming

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : IntegerProgrammingInstance) :
    integerProgrammingDec (bitEncode i) = true ↔ WellFormed i ∧ IntegerProgrammingFeasible i := by
  simp [integerProgrammingDec, bitDecode_bitEncode]

/-- One variable, the constraint `y ≤ c`, the objective `y` and the bound `2`. -/
private abbrev upTo (c : ℕ) : IntegerProgrammingInstance :=
  (1, [([(1, 0)], (c, 0))], [(1, 0)], (2, 0))

/-- `y = 2` meets `y ≤ 2` and `y ≥ 2`. -/
private theorem upTo_two_feasible : IntegerProgrammingFeasible (upTo 2) :=
  ⟨[2], rfl, by simp [dot, toInt], by simp [dot, toInt]⟩

/-- `y ≤ 1` and `y ≥ 2` are incompatible. -/
private theorem upTo_one_infeasible : ¬ IntegerProgrammingFeasible (upTo 1) := by
  rintro ⟨y, hl, hc, hb⟩
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
  have h := hc _ (List.mem_singleton_self _)
  simp [dot, toInt] at h hb
  omega

/-- The decision problem accepts the encoding of `upTo 2`. -/
example : integerProgrammingDec (bitEncode (upTo 2)) = true := by
  have hw : WellFormed (upTo 2) := by unfold WellFormed; decide
  simp [integerProgrammingDec, bitDecode_bitEncode, hw, upTo_two_feasible]

/-- It rejects the encoding of the well-formed instance `upTo 1`. -/
example : WellFormed (upTo 1) ∧ integerProgrammingDec (bitEncode (upTo 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [integerProgrammingDec, bitDecode_bitEncode, upTo_one_infeasible]

/-- Convention: the pair `(p, q)` stands for the integer `p - q`. -/
example : toInt (1, 4) = -3 := by decide

/-- A negative objective and bound: `-y ≥ -3` holds at `y = 3`. -/
example : IntegerProgrammingFeasible (1, [], [(0, 1)], (0, 3)) :=
  ⟨[3], rfl, by simp, by simp [dot, toInt]⟩

/-- Convention: `dot` truncates to the shorter tuple (`zipWith`). -/
example : dot [(1, 0), (1, 0)] [5] = 5 := by simp [dot, toInt]

/-- Malformed: an empty objective tuple with `m = 1`. The dot product with it is `0`, so the
feasibility predicate alone accepts the bound `0`. -/
example : IntegerProgrammingFeasible (1, [], [], (0, 0)) ∧
    ¬ WellFormed ((1, [], [], (0, 0)) : IntegerProgrammingInstance) ∧
    integerProgrammingDec (bitEncode ((1, [], [], (0, 0)) : IntegerProgrammingInstance)) =
      false := by
  have hw : ¬ WellFormed ((1, [], [], (0, 0)) : IntegerProgrammingInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨[0], rfl, by simp, by simp [dot, toInt]⟩, hw,
    by simp [integerProgrammingDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a constraint tuple of length `2` with `m = 1`. -/
example : ¬ WellFormed ((1, [([(1, 0), (1, 0)], (0, 0))], [(1, 0)], (0, 0)) :
    IntegerProgrammingInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : integerProgrammingDec [true] = false := by
  have h : bitDecode (α := IntegerProgrammingInstance) [true] = none := rfl
  simp [integerProgrammingDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntegerProgramming
