/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MicrocodeBitOptimizationDefs

namespace MetaMathlibExt.Complexity.NPComplete.MicrocodeBitOptimization

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two micro-commands used together by one micro-instruction, bound `K`. -/
private abbrev together (K : ℕ) : MicrocodeBitOptimizationInstance := (2, [[0, 1]], K)

example (i : MicrocodeBitOptimizationInstance) :
    microcodeBitOptimizationDec (bitEncode i) = true ↔
      WellFormed i ∧ MicrocodeBitOptimizationFeasible i := by
  simp [microcodeBitOptimizationDec, bitDecode_bitEncode]

/-- A field for `k` micro-commands needs `⌈log₂(k + 1)⌉` bits: `0`, `1`, `2` and `2` bits for
`k = 0, 1, 2, 3`. -/
example : Nat.clog 2 1 = 0 ∧ Nat.clog 2 2 = 1 ∧ Nat.clog 2 3 = 2 ∧ Nat.clog 2 4 = 2 := by
  decide

/-- Commands used by one micro-instruction go to different fields of one bit each. -/
private theorem together_two_feasible : MicrocodeBitOptimizationFeasible (together 2) :=
  ⟨id, by decide⟩

/-- The two commands need two nonempty fields, hence two bits. -/
private theorem together_one_infeasible : ¬ MicrocodeBitOptimizationFeasible (together 1) := by
  unfold MicrocodeBitOptimizationFeasible; decide

/-- Without a shared micro-instruction three commands fit in one field of two bits. -/
example : MicrocodeBitOptimizationFeasible ((3, [], 2) : MicrocodeBitOptimizationInstance) :=
  ⟨fun _ => 0, by decide⟩

/-- The decision problem accepts the encoding of `together 2`. -/
example : microcodeBitOptimizationDec (bitEncode (together 2)) = true := by
  have hw : WellFormed (together 2) := by unfold WellFormed; decide
  simp [microcodeBitOptimizationDec, bitDecode_bitEncode, hw, together_two_feasible]

/-- It rejects the encoding of the well-formed instance `together 1`. -/
example : WellFormed (together 1) ∧
    microcodeBitOptimizationDec (bitEncode (together 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [microcodeBitOptimizationDec, bitDecode_bitEncode, together_one_infeasible]

/-- Malformed: a repeated micro-command, a command out of range, or the bound `0`. -/
example : ¬ WellFormed ((2, [[0, 0]], 1) : MicrocodeBitOptimizationInstance) ∧
    ¬ WellFormed ((2, [[2]], 1) : MicrocodeBitOptimizationInstance) ∧
    ¬ WellFormed ((2, [], 0) : MicrocodeBitOptimizationInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : microcodeBitOptimizationDec [true] = false := by
  have h : bitDecode (α := MicrocodeBitOptimizationInstance) [true] = none := rfl
  simp [microcodeBitOptimizationDec, h]

end MetaMathlibExt.Complexity.NPComplete.MicrocodeBitOptimization
