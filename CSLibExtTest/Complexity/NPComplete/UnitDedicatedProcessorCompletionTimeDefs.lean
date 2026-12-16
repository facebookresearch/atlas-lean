/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitDedicatedProcessorCompletionTimeDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorCompletionTime

open UnitDedicatedProcessorMakespan (UnitDedicatedProcessorInstance WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : UnitDedicatedProcessorInstance) :
    unitDedicatedProcessorCompletionTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitDedicatedProcessorCompletionTimeFeasible i := by
  simp [unitDedicatedProcessorCompletionTimeDec, bitDecode_bitEncode]

/-- Two processors; task `0` needs processor `0`, task `1` needs the set `f`; bound `K`. -/
private abbrev two (f : List ℕ) (K : ℕ) : UnitDedicatedProcessorInstance := (2, [[0], f], K)

/-- Tasks on different processors both complete at `1`: total `2`. -/
private theorem apart_two : UnitDedicatedProcessorCompletionTimeFeasible (two [1] 2) :=
  ⟨fun _ => 0, by decide, by decide⟩

/-- Tasks sharing processor `0` complete at different times, so the total is at least `3`. -/
private theorem shared_two : ¬ UnitDedicatedProcessorCompletionTimeFeasible (two [0, 1] 2) := by
  rintro ⟨s, hK, hd⟩
  have d := hd ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ⟨0, by simp, by simp⟩
  change ∑ j : Fin 2, (s j + 1) ≤ 2 at hK
  rw [Fin.sum_univ_two] at hK
  change s ⟨0, by decide⟩ + 1 + (s ⟨1, by decide⟩ + 1) ≤ 2 at hK
  omega

/-- With bound `3` the shared tasks complete at `1` and `2`. -/
example : UnitDedicatedProcessorCompletionTimeFeasible (two [0, 1] 3) :=
  ⟨fun j => j.1, by decide, by decide⟩

/-- The decision problem accepts the encoding of `two [1] 2`. -/
example : unitDedicatedProcessorCompletionTimeDec (bitEncode (two [1] 2)) = true := by
  have hw : WellFormed (two [1] 2) := by unfold WellFormed; decide
  simp [unitDedicatedProcessorCompletionTimeDec, bitDecode_bitEncode, hw, apart_two]

/-- It rejects the encoding of the well-formed instance `two [0, 1] 2`. -/
example : WellFormed (two [0, 1] 2) ∧
    unitDedicatedProcessorCompletionTimeDec (bitEncode (two [0, 1] 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [unitDedicatedProcessorCompletionTimeDec, bitDecode_bitEncode, shared_two]

/-- Malformed: processor `2` of two, though the tasks complete at `1` each. -/
example : UnitDedicatedProcessorCompletionTimeFeasible (two [2] 2) ∧ ¬ WellFormed (two [2] 2) :=
  ⟨⟨fun _ => 0, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitDedicatedProcessorCompletionTimeDec [true] = false := by
  have h : bitDecode (α := UnitDedicatedProcessorInstance) [true] = none := rfl
  simp [unitDedicatedProcessorCompletionTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorCompletionTime
