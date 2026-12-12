/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseLatenessDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseLateness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : TwoMachineUnitNoWaitJobShopReleaseLatenessInstance) :
    twoMachineUnitNoWaitJobShopReleaseLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoMachineUnitNoWaitJobShopReleaseLatenessFeasible i := by
  simp [twoMachineUnitNoWaitJobShopReleaseLatenessDec, bitDecode_bitEncode]

/-- Two one-operation jobs starting on machine `1`, released at `0`, due at `1`; bound
`K⁺ - K⁻`. -/
private abbrev two (K : ℕ × ℕ) : TwoMachineUnitNoWaitJobShopReleaseLatenessInstance :=
  ([(1, 1, 0, (1, 0)), (1, 1, 0, (1, 0))], K)

/-- The jobs run at `0` and `1` on machine `1`; the second completes at `2`, lateness `1`. -/
private theorem two_one_feasible :
    TwoMachineUnitNoWaitJobShopReleaseLatenessFeasible (two (1, 0)) :=
  ⟨fun o => o.1, by decide, by decide, by decide, by decide⟩

/-- Lateness `0` needs both jobs to start at `0` on machine `1`. -/
private theorem two_zero_infeasible :
    ¬ TwoMachineUnitNoWaitJobShopReleaseLatenessFeasible (two (0, 0)) := by
  rintro ⟨σ, hm, -, -, hd⟩
  have a := hd ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have b := hd ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  have c := hm ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ (by decide) rfl
  change ((σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ + 1 : ℕ) : ℤ) - ((1 : ℤ) - 0) ≤ (0 : ℤ) - 0 at a
  change ((σ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ + 1 : ℕ) : ℤ) - ((1 : ℤ) - 0) ≤ (0 : ℤ) - 0 at b
  omega

/-- The decision problem accepts the encoding of `two (1, 0)`. -/
example : twoMachineUnitNoWaitJobShopReleaseLatenessDec (bitEncode (two (1, 0))) = true := by
  have hw : WellFormed (two (1, 0)) := by unfold WellFormed; decide
  simp [twoMachineUnitNoWaitJobShopReleaseLatenessDec, bitDecode_bitEncode, hw, two_one_feasible]

/-- It rejects the encoding of the well-formed instance `two (0, 0)`. -/
example : WellFormed (two (0, 0)) ∧
    twoMachineUnitNoWaitJobShopReleaseLatenessDec (bitEncode (two (0, 0))) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoMachineUnitNoWaitJobShopReleaseLatenessDec, bitDecode_bitEncode,
    two_zero_infeasible]

/-- Operations alternate machines: a two-operation job starting on machine `1` runs its second
operation on machine `2`. -/
example : machine ([(1, 2, 0, (0, 0))], (0, 0)) ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ = 1 ∧
    machine ([(1, 2, 0, (0, 0))], (0, 0)) ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩ = 2 := by
  decide

/-- Negative bounds: a job released at `2` and due at `5` completes at `3`, lateness `-2`, which
meets `K = 0 - 2` but not `K = 0 - 3`. -/
example : TwoMachineUnitNoWaitJobShopReleaseLatenessFeasible ([(1, 1, 2, (5, 0))], (0, 2)) ∧
    ¬ TwoMachineUnitNoWaitJobShopReleaseLatenessFeasible ([(1, 1, 2, (5, 0))], (0, 3)) := by
  refine ⟨⟨fun _ => 2, by decide, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨σ, -, -, hr, hd⟩
  have a := hd ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have r := hr ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  change ((σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ + 1 : ℕ) : ℤ) - ((5 : ℤ) - 0) ≤ (0 : ℤ) - 3 at a
  change 2 ≤ σ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ at r
  omega

/-- Malformed: first machine `3`. The feasibility predicate alone accepts the instance, so
`WellFormed` is what rejects it. -/
example : TwoMachineUnitNoWaitJobShopReleaseLatenessFeasible ([(3, 1, 0, (1, 0))], (0, 0)) ∧
    ¬ WellFormed (([(3, 1, 0, (1, 0))], (0, 0)) :
      TwoMachineUnitNoWaitJobShopReleaseLatenessInstance) ∧
    twoMachineUnitNoWaitJobShopReleaseLatenessDec (bitEncode (([(3, 1, 0, (1, 0))], (0, 0)) :
      TwoMachineUnitNoWaitJobShopReleaseLatenessInstance)) = false := by
  have hw : ¬ WellFormed (([(3, 1, 0, (1, 0))], (0, 0)) :
      TwoMachineUnitNoWaitJobShopReleaseLatenessInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, by decide, by decide, by decide, by decide⟩, hw, ?_⟩
  simp [twoMachineUnitNoWaitJobShopReleaseLatenessDec, bitDecode_bitEncode, hw]

/-- Malformed: a job with no operations. -/
example : ¬ WellFormed (([(1, 0, 0, (1, 0))], (0, 0)) :
    TwoMachineUnitNoWaitJobShopReleaseLatenessInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoMachineUnitNoWaitJobShopReleaseLatenessDec [true] = false := by
  have h : bitDecode (α := TwoMachineUnitNoWaitJobShopReleaseLatenessInstance) [true] = none := rfl
  simp [twoMachineUnitNoWaitJobShopReleaseLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseLateness
