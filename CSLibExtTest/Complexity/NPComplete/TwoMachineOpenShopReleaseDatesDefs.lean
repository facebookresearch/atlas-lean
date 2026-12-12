/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDatesDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDates

open TwoMachineFlowShopReleaseDates (TwoMachineFlowShopReleaseDatesInstance WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : TwoMachineFlowShopReleaseDatesInstance) :
    twoMachineOpenShopReleaseDatesDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoMachineOpenShopReleaseDatesFeasible i := by
  simp [twoMachineOpenShopReleaseDatesDec, bitDecode_bitEncode]

/-- One job of two unit tasks released at `1`, makespan bound `K`. -/
private abbrev one (K : ℕ) : TwoMachineFlowShopReleaseDatesInstance := ((2, [[1, 1]], K), [1])

/-- The job's tasks run on `[1, 2)` and `[2, 3)`, in either processor order. -/
private theorem one_three : TwoMachineOpenShopReleaseDatesFeasible (one 3) :=
  ⟨fun p _ => 1 + p.1, by decide, by decide, by decide, by decide⟩

/-- The reverse order also works: an open shop fixes no processor order. -/
example : TwoMachineOpenShopReleaseDatesFeasible (one 3) :=
  ⟨fun p _ => 2 - p.1, by decide, by decide, by decide, by decide⟩

/-- Both tasks start at `1` or later and may not overlap, so one ends at `3`. -/
private theorem one_two : ¬ TwoMachineOpenShopReleaseDatesFeasible (one 2) := by
  rintro ⟨σ, hend, -, hjob, hr⟩
  have e0 := hend ⟨0, by decide⟩ ⟨0, by decide⟩
  have e1 := hend ⟨1, by decide⟩ ⟨0, by decide⟩
  have r0 := hr ⟨0, by decide⟩ ⟨0, by decide⟩
  have r1 := hr ⟨1, by decide⟩ ⟨0, by decide⟩
  have d := hjob ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  change σ _ _ + 1 ≤ 2 at e0 e1
  change 1 ≤ σ _ _ at r0 r1
  change σ _ _ + 1 ≤ σ _ _ ∨ σ _ _ + 1 ≤ σ _ _ at d
  omega

/-- The decision problem accepts the encoding of `one 3`. -/
example : twoMachineOpenShopReleaseDatesDec (bitEncode (one 3)) = true := by
  have hw : WellFormed (one 3) := by unfold WellFormed; decide
  simp [twoMachineOpenShopReleaseDatesDec, bitDecode_bitEncode, hw, one_three]

/-- It rejects the encoding of the well-formed instance `one 2`. -/
example : WellFormed (one 2) ∧ twoMachineOpenShopReleaseDatesDec (bitEncode (one 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoMachineOpenShopReleaseDatesDec, bitDecode_bitEncode, one_two]

/-- Malformed: no release date listed, which reads as `0`, so the job fits by `2`. -/
example : TwoMachineOpenShopReleaseDatesFeasible ((2, [[1, 1]], 2), []) ∧
    ¬ WellFormed (((2, [[1, 1]], 2), []) : TwoMachineFlowShopReleaseDatesInstance) :=
  ⟨⟨fun p _ => p.1, by decide, by decide, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- Malformed: three processors, or a job of one task. -/
example : ¬ WellFormed (((3, [[1, 1, 1]], 5), [0]) : TwoMachineFlowShopReleaseDatesInstance) ∧
    ¬ WellFormed (((2, [[1]], 5), [0]) : TwoMachineFlowShopReleaseDatesInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoMachineOpenShopReleaseDatesDec [true] = false := by
  have h : bitDecode (α := TwoMachineFlowShopReleaseDatesInstance) [true] = none := rfl
  simp [twoMachineOpenShopReleaseDatesDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDates
