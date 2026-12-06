/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnrelatedMachinesMakespanTwoDefs

namespace MetaMathlibExt.Complexity.NPComplete.UnrelatedMachinesMakespanTwo

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two machines and two jobs: job `0` takes `2` units on machine `0` and `3` on machine `1`, and
job `1` the reverse. -/
private abbrev crossed : UnrelatedMachinesMakespanTwoInstance := (2, [[2, 3], [3, 2]])

/-- One machine and two jobs of lengths `1` and `2`. -/
private abbrev oneMachine : UnrelatedMachinesMakespanTwoInstance := (1, [[1], [2]])

example (i : UnrelatedMachinesMakespanTwoInstance) :
    unrelatedMachinesMakespanTwoDec (bitEncode i) = true ↔
      WellFormed i ∧ UnrelatedMachinesMakespanTwoFeasible i := by
  simp [unrelatedMachinesMakespanTwoDec, bitDecode_bitEncode]

/-- Processing times are read machine first: entry `k` of row `j`. -/
example : processingTime crossed ⟨0, by decide⟩ ⟨1, by decide⟩ = 3 := rfl

/-- A missing entry reads as `0`. -/
example :
    processingTime ((2, [[1]]) : UnrelatedMachinesMakespanTwoInstance) ⟨0, by decide⟩
      ⟨1, by decide⟩ = 0 := rfl

/-- Job `0` on machine `0` and job `1` on machine `1` gives each machine load `2`. -/
private theorem crossed_feasible : UnrelatedMachinesMakespanTwoFeasible crossed :=
  ⟨fun j => ⟨j.1, j.2⟩, by decide⟩

/-- Swapping the two jobs gives each machine load `3`. -/
example :
    ¬ ∀ k : Machine crossed,
      ∑ j ∈ Finset.univ.filter (fun j : Job crossed => (⟨1 - j.1, by omega⟩ : Fin 2) = k),
        processingTime crossed j k ≤ 2 := by
  decide

/-- On one machine both jobs run, for a load of `1 + 2 = 3`. -/
private theorem oneMachine_infeasible : ¬ UnrelatedMachinesMakespanTwoFeasible oneMachine := by
  rintro ⟨σ, h⟩
  have hσ : σ = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
  subst hσ
  exact absurd (h 0) (by decide)

/-- The decision problem accepts the encoding of `crossed`. -/
example : unrelatedMachinesMakespanTwoDec (bitEncode crossed) = true := by
  have hw : WellFormed crossed := by unfold WellFormed; decide
  simp [unrelatedMachinesMakespanTwoDec, bitDecode_bitEncode, hw, crossed_feasible]

/-- It rejects the encoding of the well-formed instance `oneMachine`. -/
example : WellFormed oneMachine ∧
    unrelatedMachinesMakespanTwoDec (bitEncode oneMachine) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [unrelatedMachinesMakespanTwoDec, bitDecode_bitEncode, oneMachine_infeasible]

private theorem rejects_malformed (i : UnrelatedMachinesMakespanTwoInstance)
    (h : ¬ WellFormed i) :
    unrelatedMachinesMakespanTwoDec (bitEncode i) = false := by
  simp [unrelatedMachinesMakespanTwoDec, bitDecode_bitEncode, h]

/-- A job must specify a processing time on each machine. -/
example :
    unrelatedMachinesMakespanTwoDec
      (bitEncode ((2, [[1]]) : UnrelatedMachinesMakespanTwoInstance)) = false := by
  apply rejects_malformed _
  unfold WellFormed
  decide

/-- A processing time `0` is malformed, although the instance is feasible. -/
example :
    UnrelatedMachinesMakespanTwoFeasible ((1, [[0]]) : UnrelatedMachinesMakespanTwoInstance) ∧
      unrelatedMachinesMakespanTwoDec
        (bitEncode ((1, [[0]]) : UnrelatedMachinesMakespanTwoInstance)) = false :=
  ⟨⟨fun _ => 0, by decide⟩, rejects_malformed _ (by unfold WellFormed; decide)⟩

/-- No machines is malformed. -/
example : ¬ WellFormed ((0, []) : UnrelatedMachinesMakespanTwoInstance) := by
  unfold WellFormed; decide

private theorem rejects_undecodable (bits : List Bool)
    (h : bitDecode (α := UnrelatedMachinesMakespanTwoInstance) bits = none) :
    unrelatedMachinesMakespanTwoDec bits = false := by
  simp [unrelatedMachinesMakespanTwoDec, h]

/-- A lone continuation bit is a truncated instance encoding. -/
example : unrelatedMachinesMakespanTwoDec [true] = false :=
  rejects_undecodable [true] rfl

end MetaMathlibExt.Complexity.NPComplete.UnrelatedMachinesMakespanTwo
