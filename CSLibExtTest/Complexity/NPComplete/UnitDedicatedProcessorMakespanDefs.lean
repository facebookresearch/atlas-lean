/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespan

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : UnitDedicatedProcessorInstance) :
    unitDedicatedProcessorMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitDedicatedProcessorMakespanFeasible i := by
  simp [unitDedicatedProcessorMakespanDec, bitDecode_bitEncode]

/-- Two processors; task `0` needs processor `0`, task `1` needs the set `f`; bound `K`. -/
private abbrev two (f : List ℕ) (K : ℕ) : UnitDedicatedProcessorInstance := (2, [[0], f], K)

/-- Tasks on different processors both run at `0`. -/
private theorem apart_one : UnitDedicatedProcessorMakespanFeasible (two [1] 1) :=
  ⟨fun _ => 0, by decide, by decide⟩

/-- Task `1` also needs processor `0`, so the two tasks run at different times. -/
private theorem shared_one : ¬ UnitDedicatedProcessorMakespanFeasible (two [0, 1] 1) := by
  rintro ⟨s, hK, hd⟩
  have d := hd ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ⟨0, by simp, by simp⟩
  have e0 := hK ⟨0, by decide⟩
  have e1 := hK ⟨1, by decide⟩
  change s _ + 1 ≤ 1 at e0 e1
  omega

/-- With bound `2` the shared tasks run one after the other. -/
example : UnitDedicatedProcessorMakespanFeasible (two [0, 1] 2) :=
  ⟨fun j => j.1, by decide, by decide⟩

/-- The decision problem accepts the encoding of `two [1] 1`. -/
example : unitDedicatedProcessorMakespanDec (bitEncode (two [1] 1)) = true := by
  have hw : WellFormed (two [1] 1) := by unfold WellFormed; decide
  simp [unitDedicatedProcessorMakespanDec, bitDecode_bitEncode, hw, apart_one]

/-- It rejects the encoding of the well-formed instance `two [0, 1] 1`. -/
example : WellFormed (two [0, 1] 1) ∧
    unitDedicatedProcessorMakespanDec (bitEncode (two [0, 1] 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [unitDedicatedProcessorMakespanDec, bitDecode_bitEncode, shared_one]

/-- Malformed: processor `1` listed twice, though the tasks still run at once. -/
example : UnitDedicatedProcessorMakespanFeasible (two [1, 1] 1) ∧ ¬ WellFormed (two [1, 1] 1) :=
  ⟨⟨fun _ => 0, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- Malformed: no processors and no tasks, which is vacuously feasible; or an empty processor
set. -/
example : UnitDedicatedProcessorMakespanFeasible ((0, [], 1) : UnitDedicatedProcessorInstance) ∧
    ¬ WellFormed ((0, [], 1) : UnitDedicatedProcessorInstance) ∧ ¬ WellFormed (two [] 1) :=
  ⟨⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩, by unfold WellFormed; decide,
    by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitDedicatedProcessorMakespanDec [true] = false := by
  have h : bitDecode (α := UnitDedicatedProcessorInstance) [true] = none := rfl
  simp [unitDedicatedProcessorMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespan
