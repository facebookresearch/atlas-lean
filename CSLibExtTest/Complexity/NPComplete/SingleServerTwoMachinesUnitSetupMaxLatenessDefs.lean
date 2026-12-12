/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMaxLatenessDefs

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMaxLateness

open MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespan
  (IsSingleServerSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : SingleServerTwoMachinesUnitSetupMaxLatenessInstance) :
    singleServerTwoMachinesUnitSetupMaxLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ SingleServerTwoMachinesUnitSetupMaxLatenessFeasible i := by
  simp [singleServerTwoMachinesUnitSetupMaxLatenessDec, bitDecode_bitEncode]

/-- Two unit jobs with due dates `2` and `d₁`, and lateness bound `0`. -/
private abbrev two (d₁ : ℕ) : SingleServerTwoMachinesUnitSetupMaxLatenessInstance :=
  ([(1, 2), (1, d₁)], (0, 0))

/-- Job `0` starts at `0` on machine `0` and job `1` at `1` on machine `1`, done by `2` and `3`. -/
private theorem two_four_feasible :
    SingleServerTwoMachinesUnitSetupMaxLatenessFeasible (two 4) := by
  refine ⟨fun j => if (j : ℕ) = 0 then 0 else 1, fun j => j, ?_, ?_⟩
  · unfold IsSingleServerSchedule
    decide
  · decide

/-- Both jobs must start at `0`, but the single server cannot set up two jobs at once. -/
private theorem two_two_infeasible :
    ¬ SingleServerTwoMachinesUnitSetupMaxLatenessFeasible (two 2) := by
  rintro ⟨μ, t, ⟨hs, -⟩, hl⟩
  have h0 : t ⟨0, by decide⟩ + 1 + 1 + 0 ≤ 2 + 0 := hl ⟨0, by decide⟩
  have h1 : t ⟨1, by decide⟩ + 1 + 1 + 0 ≤ 2 + 0 := hl ⟨1, by decide⟩
  have hd := hs ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  rw [show t ⟨0, by decide⟩ = 0 by omega, show t ⟨1, by decide⟩ = 0 by omega] at hd
  revert hd
  decide

/-- The decision problem accepts the encoding of `two 4`. -/
example : singleServerTwoMachinesUnitSetupMaxLatenessDec (bitEncode (two 4)) = true := by
  have hw : WellFormed (two 4) := by unfold WellFormed; decide
  simp [singleServerTwoMachinesUnitSetupMaxLatenessDec, bitDecode_bitEncode, hw,
    two_four_feasible]

/-- It rejects the encoding of the well-formed instance `two 2`. -/
example : WellFormed (two 2) ∧
    singleServerTwoMachinesUnitSetupMaxLatenessDec (bitEncode (two 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [singleServerTwoMachinesUnitSetupMaxLatenessDec, bitDecode_bitEncode, two_two_infeasible]

/-- Malformed: no jobs. The feasibility predicate alone holds vacuously, so `WellFormed` is what
rejects it. -/
example : SingleServerTwoMachinesUnitSetupMaxLatenessFeasible ([], (0, 0)) ∧
    ¬ WellFormed (([], (0, 0)) : SingleServerTwoMachinesUnitSetupMaxLatenessInstance) ∧
    singleServerTwoMachinesUnitSetupMaxLatenessDec
      (bitEncode (([], (0, 0)) : SingleServerTwoMachinesUnitSetupMaxLatenessInstance)) = false := by
  have hw : ¬ WellFormed (([], (0, 0)) : SingleServerTwoMachinesUnitSetupMaxLatenessInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨Fin.elim0, Fin.elim0, ⟨fun j => j.elim0, fun j => j.elim0⟩, fun j => j.elim0⟩, hw, ?_⟩
  simp [singleServerTwoMachinesUnitSetupMaxLatenessDec, bitDecode_bitEncode, hw]

/-- The bound is `K⁺ - K⁻`: with `K = 0 - 3` a lone unit job due at `5` completes at `2`, which
meets lateness `-3`, while due date `4` does not. -/
example : SingleServerTwoMachinesUnitSetupMaxLatenessFeasible ([(1, 5)], (0, 3)) ∧
    ¬ SingleServerTwoMachinesUnitSetupMaxLatenessFeasible ([(1, 4)], (0, 3)) := by
  refine ⟨⟨fun _ => 0, fun _ => 0, by unfold IsSingleServerSchedule; decide, by decide⟩, ?_⟩
  rintro ⟨μ, t, -, hl⟩
  have h : t ⟨0, by decide⟩ + 1 + 1 + 3 ≤ 4 + 0 := hl ⟨0, by decide⟩
  omega

/-- A lone continuation bit is a truncated instance encoding. -/
example : singleServerTwoMachinesUnitSetupMaxLatenessDec [true] = false := by
  have h : bitDecode (α := SingleServerTwoMachinesUnitSetupMaxLatenessInstance) [true] = none :=
    rfl
  simp [singleServerTwoMachinesUnitSetupMaxLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMaxLateness
