/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EnvyFreeAllocationDefs

namespace MetaMathlibExt.Complexity.NPComplete.EnvyFreeAllocation

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two goods and two players, each valuing only one good. -/
private abbrev split : EnvyFreeAllocationInstance := (2, [[1, 0], [0, 1]])

/-- One good that both players value. -/
private abbrev contested : EnvyFreeAllocationInstance := (1, [[1], [1]])

example (i : EnvyFreeAllocationInstance) :
    envyFreeAllocationDec (bitEncode i) = true ↔
      WellFormed i ∧ EnvyFreeAllocationFeasible i := by
  simp [envyFreeAllocationDec, bitDecode_bitEncode]

/-- A missing utility reads as `0`. -/
example : utility ((2, [[1]]) : EnvyFreeAllocationInstance) ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 :=
  rfl

/-- Giving each player the good she values is envy-free. -/
private theorem split_feasible : EnvyFreeAllocationFeasible split :=
  ⟨fun g => ⟨g.1, g.2⟩, by unfold bundleUtility utility; decide⟩

/-- Whoever does not get the single good envies the other. -/
private theorem contested_infeasible : ¬ EnvyFreeAllocationFeasible contested := by
  unfold EnvyFreeAllocationFeasible bundleUtility utility; decide

/-- Player `0` values her bundle `{0}` at `1` and player `1`'s bundle at `0`. -/
example : bundleUtility split (fun g => ⟨g.1, g.2⟩) ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 ∧
    bundleUtility split (fun g => ⟨g.1, g.2⟩) ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by
  unfold bundleUtility utility; decide

/-- The decision problem accepts the encoding of `split`. -/
example : envyFreeAllocationDec (bitEncode split) = true := by
  have hw : WellFormed split := by unfold WellFormed; decide
  simp [envyFreeAllocationDec, bitDecode_bitEncode, hw, split_feasible]

/-- It rejects the encoding of the well-formed instance `contested`. -/
example : WellFormed contested ∧ envyFreeAllocationDec (bitEncode contested) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [envyFreeAllocationDec, bitDecode_bitEncode, contested_infeasible]

/-- Malformed: a row with one utility for two goods, although an envy-free allocation exists. -/
example : EnvyFreeAllocationFeasible ((2, [[1]]) : EnvyFreeAllocationInstance) ∧
    envyFreeAllocationDec (bitEncode ((2, [[1]]) : EnvyFreeAllocationInstance)) = false := by
  have hw : ¬ WellFormed ((2, [[1]]) : EnvyFreeAllocationInstance) := by unfold WellFormed; decide
  refine ⟨⟨fun _ => ⟨0, by decide⟩, by unfold bundleUtility utility; decide⟩, ?_⟩
  simp [envyFreeAllocationDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : envyFreeAllocationDec [true] = false := by
  have h : bitDecode (α := EnvyFreeAllocationInstance) [true] = none := rfl
  simp [envyFreeAllocationDec, h]

end MetaMathlibExt.Complexity.NPComplete.EnvyFreeAllocation
