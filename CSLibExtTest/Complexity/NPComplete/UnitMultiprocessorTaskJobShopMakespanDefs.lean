/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespan

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open UnitMultiPurposeJobShopMakespan (UnitMultiPurposeJobShopInstance Operation eligible
  IsMPMInstance)

/-- Two processors and two one-task jobs: task `0` needs processors `1` and `2` at once, task `1`
needs processor `1`; makespan bound `K`. -/
private abbrev shared (K : ℕ) : UnitMultiPurposeJobShopInstance := (2, [[[1, 2]], [[1]]], K)

example (i : UnitMultiPurposeJobShopInstance) :
    unitMultiprocessorTaskJobShopMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitMultiprocessorTaskJobShopMakespanFeasible i := by
  simp [unitMultiprocessorTaskJobShopMakespanDec, bitDecode_bitEncode]

/-- Unlike the multi-purpose job shop, a task occupies every listed processor: the two tasks
share processor `1`, so they run one after the other and finish by `2`. -/
private theorem shared_two_feasible : UnitMultiprocessorTaskJobShopMakespanFeasible (shared 2) := by
  refine ⟨fun t => t.1, ⟨?_, by decide⟩, by decide⟩
  have h : ∀ t t' : Operation (shared 2), t ≠ t' → (t.1 : ℕ) ≠ t'.1 := by decide
  exact fun t t' hne _ => h t t' hne

/-- Both tasks need processor `1`, so they cannot both run in `[0, 1)`. -/
private theorem shared_one_infeasible :
    ¬ UnitMultiprocessorTaskJobShopMakespanFeasible (shared 1) := by
  rintro ⟨σ, ⟨hdis, -⟩, hK⟩
  have a := hK ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have b := hK ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  exact hdis ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ (by decide)
    ⟨1, by decide, by decide⟩ (by change σ _ + 1 ≤ 1 at a b; omega)

/-- Two tasks on different processors may run at the same time. -/
example : UnitMultiprocessorTaskJobShopMakespanFeasible (2, [[[1]], [[2]]], 1) := by
  refine ⟨fun _ => 0, ⟨?_, by decide⟩, by decide⟩
  have h : ∀ t t' : Operation ((2, [[[1]], [[2]]], 1) : UnitMultiPurposeJobShopInstance),
      t ≠ t' → ∀ M ∈ eligible _ t, M ∉ eligible _ t' := by
    unfold eligible; decide
  exact fun t t' hne ⟨M, h1, h2⟩ => absurd h2 (h t t' hne M h1)

/-- The decision problem accepts the encoding of `shared 2`. -/
example : unitMultiprocessorTaskJobShopMakespanDec (bitEncode (shared 2)) = true := by
  have hw : WellFormed (shared 2) := by unfold WellFormed IsMPMInstance; decide
  simp [unitMultiprocessorTaskJobShopMakespanDec, bitDecode_bitEncode, hw, shared_two_feasible]

/-- It rejects the encoding of the well-formed instance `shared 1`. -/
example : WellFormed (shared 1) ∧
    unitMultiprocessorTaskJobShopMakespanDec (bitEncode (shared 1)) = false := by
  refine ⟨by unfold WellFormed IsMPMInstance; decide, ?_⟩
  simp [unitMultiprocessorTaskJobShopMakespanDec, bitDecode_bitEncode, shared_one_infeasible]

/-- Malformed: three processors instead of two. -/
example : ¬ WellFormed ((3, [[[1]]], 1) : UnitMultiPurposeJobShopInstance) := by
  unfold WellFormed IsMPMInstance; decide

/-- Malformed: processor `3` is outside `{1, 2}`. -/
example : ¬ WellFormed ((2, [[[3]]], 1) : UnitMultiPurposeJobShopInstance) := by
  unfold WellFormed IsMPMInstance; decide

/-- Malformed: a task with an empty processor set. -/
example : ¬ WellFormed ((2, [[[]]], 1) : UnitMultiPurposeJobShopInstance) := by
  unfold WellFormed IsMPMInstance; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitMultiprocessorTaskJobShopMakespanDec [true] = false := by
  have h : bitDecode (α := UnitMultiPurposeJobShopInstance) [true] = none := rfl
  simp [unitMultiprocessorTaskJobShopMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespan
