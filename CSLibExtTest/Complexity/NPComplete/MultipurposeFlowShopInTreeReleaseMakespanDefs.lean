/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespan

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed Prec PrecedenceWellFormed
  IsPrecedenceSchedule completionTime)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeFlowShopInTreeReleaseMakespanInstance) :
    multipurposeFlowShopInTreeReleaseMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeFlowShopInTreeReleaseMakespanFeasible i := by
  simp [multipurposeFlowShopInTreeReleaseMakespanDec, bitDecode_bitEncode]

/-- The empty relation is a strict order. -/
private theorem strictOrder_nil (n : ℕ) : IsStrictOrder (Fin n) (Prec []) where
  irrefl a h := by simp [Prec] at h
  trans a b c h := by simp [Prec] at h

/-- The single pair `0 → 1` is a strict order. -/
private theorem strictOrder_arc (n : ℕ) : IsStrictOrder (Fin n) (Prec [(0, 1)]) where
  irrefl a h := by simp [Prec] at h; omega
  trans a b c h h' := by simp [Prec] at h h'; omega

/-- Two jobs released at `0` with `0 → 1` on one machine, and the bound `2`. -/
private abbrev chain : MultipurposeFlowShopInTreeReleaseMakespanInstance :=
  (1, [[0]], [0, 0], [(0, 1)], 2)

/-- One job released at `1`, and the bound `1`. -/
private abbrev late : MultipurposeFlowShopInTreeReleaseMakespanInstance := (1, [[0]], [1], [], 1)

/-- `chain` is well formed. -/
private theorem chain_wellFormed : WellFormed chain := by
  refine ⟨?_, ?_, ⟨?_, strictOrder_arc 2⟩, ?_⟩
  · unfold StagesWellFormed; decide
  · decide
  · decide
  · unfold ImmediateSuccessor Prec; decide

/-- Job `0` at `0`, job `1` at `1`. -/
private theorem chain_feasible : MultipurposeFlowShopInTreeReleaseMakespanFeasible chain :=
  ⟨fun j _ => j, fun _ _ => 0, by
    unfold IsPrecedenceSchedule MultipurposeFlowShopPrecedenceMakespan.IsMPMFlowShopSchedule
      completionTime Prec
    decide, by unfold releaseDate; decide, by unfold completionTime; decide⟩

/-- The job starts at its release date `1` or later and completes at `2` or later. -/
private theorem late_infeasible : ¬ MultipurposeFlowShopInTreeReleaseMakespanFeasible late := by
  rintro ⟨σ, a, -, hr, hK⟩
  have c0 : σ 0 0 + 1 ≤ completionTime (fun _ _ => 1) σ 0 :=
    Finset.le_sup (f := fun s => σ 0 s + 1) (Finset.mem_univ 0)
  have r0 : 1 ≤ σ 0 0 := hr 0 0
  have k0 : completionTime (fun _ _ => 1) σ 0 ≤ 1 := hK 0
  omega

/-- The decision problem accepts the encoding of `chain`. -/
example : multipurposeFlowShopInTreeReleaseMakespanDec (bitEncode chain) = true := by
  simp [multipurposeFlowShopInTreeReleaseMakespanDec, bitDecode_bitEncode, chain_wellFormed,
    chain_feasible]

/-- It rejects the encoding of the well-formed instance `late`. -/
example : WellFormed late ∧
    multipurposeFlowShopInTreeReleaseMakespanDec (bitEncode late) = false := by
  refine ⟨⟨by unfold StagesWellFormed; decide, by decide, ⟨by decide, strictOrder_nil 1⟩,
    by unfold ImmediateSuccessor Prec; decide⟩, ?_⟩
  simp [multipurposeFlowShopInTreeReleaseMakespanDec, bitDecode_bitEncode, late_infeasible]

/-- The precedence must be an in-tree: job `0` with the two immediate successors `1` and `2` is
rejected, and jobs `0` and `1` with the one immediate successor `2` are accepted. -/
example : ¬ (∀ j a b, ImmediateSuccessor (1, [[0]], [0, 0, 0], [(0, 1), (0, 2)], 3) j a →
      ImmediateSuccessor (1, [[0]], [0, 0, 0], [(0, 1), (0, 2)], 3) j b → a = b) ∧
    (∀ j a b, ImmediateSuccessor (1, [[0]], [0, 0, 0], [(0, 2), (1, 2)], 3) j a →
      ImmediateSuccessor (1, [[0]], [0, 0, 0], [(0, 2), (1, 2)], 3) j b → a = b) := by
  refine ⟨fun h => absurd (h 0 1 2 ⟨by simp [Prec], by unfold Prec; decide⟩
    ⟨by simp [Prec], by unfold Prec; decide⟩) (by decide), fun j a b ha hb => ?_⟩
  have h1 := ha.1
  have h2 := hb.1
  simp [Prec] at h1 h2
  exact Fin.ext (by omega)

/-- Malformed: the stage machine set lists machine `5` of one. Machine `0` is also listed, so
the feasibility predicate alone accepts the instance. -/
example : MultipurposeFlowShopInTreeReleaseMakespanFeasible (1, [[0, 5]], [0], [], 1) ∧
    ¬ WellFormed ((1, [[0, 5]], [0], [], 1) : MultipurposeFlowShopInTreeReleaseMakespanInstance) ∧
    multipurposeFlowShopInTreeReleaseMakespanDec (bitEncode ((1, [[0, 5]], [0], [], 1) :
      MultipurposeFlowShopInTreeReleaseMakespanInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[0, 5]], [0], [], 1) :
      MultipurposeFlowShopInTreeReleaseMakespanInstance) := fun h => absurd h.1 (by
    unfold StagesWellFormed; decide)
  refine ⟨⟨fun _ _ => 0, fun _ _ => 0, by
    unfold IsPrecedenceSchedule MultipurposeFlowShopPrecedenceMakespan.IsMPMFlowShopSchedule
      completionTime Prec
    decide, by unfold releaseDate; decide, by unfold completionTime; decide⟩, hw, ?_⟩
  simp [multipurposeFlowShopInTreeReleaseMakespanDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeFlowShopInTreeReleaseMakespanDec [true] = false := by
  have h : bitDecode (α := MultipurposeFlowShopInTreeReleaseMakespanInstance) [true] = none := rfl
  simp [multipurposeFlowShopInTreeReleaseMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespan
