/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeReleaseMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeReleaseMakespan

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed PrecedenceWellFormed completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopPrecedenceSchedule)
open MultipurposeFlowShopInTreeReleaseMakespan
  (MultipurposeFlowShopInTreeReleaseMakespanInstance Job Stage releaseDate ImmediateSuccessor)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeFlowShopInTreeReleaseMakespanInstance) :
    multipurposeOpenShopOutTreeReleaseMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeOpenShopOutTreeReleaseMakespanFeasible i := by
  simp [multipurposeOpenShopOutTreeReleaseMakespanDec, bitDecode_bitEncode]

/-- The empty relation is a strict order. -/
private theorem strictOrder_nil (n : ℕ) :
    IsStrictOrder (Fin n) (MultipurposeFlowShopPrecedenceMakespan.Prec []) where
  irrefl a h := by simp [MultipurposeFlowShopPrecedenceMakespan.Prec] at h
  trans a b c h := by simp [MultipurposeFlowShopPrecedenceMakespan.Prec] at h

/-- One unit job on one machine released at `r`, and the bound `K`. -/
private abbrev one (r K : ℕ) : MultipurposeFlowShopInTreeReleaseMakespanInstance :=
  (1, [[0]], [r], [], K)

/-- `one r K` is well formed. -/
private theorem one_wellFormed (r K : ℕ) : WellFormed (one r K) := by
  refine ⟨by dsimp only [one, StagesWellFormed]; decide, by dsimp only [one]; decide,
    List.cons_ne_nil _ _, ⟨by simp, strictOrder_nil 1⟩, ?_⟩
  intro k a b ha hb
  exact absurd ha.1 (by simp [MultipurposeFlowShopPrecedenceMakespan.Prec])

/-- The single schedule `σ = 0` of one unit job on one machine. -/
private theorem one_schedule :
    IsMPMOpenShopPrecedenceSchedule (n := 1) 1 [[0]] [] (fun _ _ => 0) (fun _ _ => 0) := by
  unfold IsMPMOpenShopPrecedenceSchedule
    MultipurposeOpenShopPrecedenceMakespan.IsMPMOpenShopSchedule completionTime
    MultipurposeFlowShopPrecedenceMakespan.Prec
  decide

/-- Released at `0`, the job completes at `1`. -/
private theorem one_feasible : MultipurposeOpenShopOutTreeReleaseMakespanFeasible (one 0 1) :=
  ⟨fun _ _ => 0, fun _ _ => 0, one_schedule, by unfold releaseDate; decide, by
    unfold completionTime; decide⟩

/-- Released at `1`, the job completes at `2` or later. -/
private theorem late_infeasible :
    ¬ MultipurposeOpenShopOutTreeReleaseMakespanFeasible (one 1 1) := by
  rintro ⟨σ, a, -, hr, hK⟩
  have c0 : σ 0 0 + 1 ≤ completionTime (fun _ _ => 1) σ 0 :=
    Finset.le_sup (f := fun s => σ 0 s + 1) (Finset.mem_univ 0)
  have r0 : 1 ≤ σ 0 0 := hr 0 0
  have k0 : completionTime (fun _ _ => 1) σ 0 ≤ 1 := hK 0
  omega

/-- The decision problem accepts the encoding of `one 0 1`. -/
example : multipurposeOpenShopOutTreeReleaseMakespanDec (bitEncode (one 0 1)) = true := by
  simp [multipurposeOpenShopOutTreeReleaseMakespanDec, bitDecode_bitEncode, one_wellFormed,
    one_feasible]

/-- It rejects the encoding of the well-formed instance `one 1 1`. -/
example : WellFormed (one 1 1) ∧
    multipurposeOpenShopOutTreeReleaseMakespanDec (bitEncode (one 1 1)) = false :=
  ⟨one_wellFormed _ _, by
    simp [multipurposeOpenShopOutTreeReleaseMakespanDec, bitDecode_bitEncode, late_infeasible]⟩

/-- Three jobs with the given pairs. -/
private abbrev three (prs : List (ℕ × ℕ)) : MultipurposeFlowShopInTreeReleaseMakespanInstance :=
  (1, [[0]], [0, 0, 0], prs, 3)

/-- Unlike the in-tree flow shop it reuses, the precedence must be an out-tree: job `2` with the
two immediate predecessors `0` and `1` is rejected, and job `0` with two immediate successors is
accepted. -/
example : ¬ (∀ k a b, ImmediateSuccessor (three [(0, 2), (1, 2)]) a k →
      ImmediateSuccessor (three [(0, 2), (1, 2)]) b k → a = b) ∧
    (∀ k a b, ImmediateSuccessor (three [(0, 1), (0, 2)]) a k →
      ImmediateSuccessor (three [(0, 1), (0, 2)]) b k → a = b) := by
  refine ⟨fun h => absurd (h 2 0 1 ⟨by simp [MultipurposeFlowShopPrecedenceMakespan.Prec], by
      unfold MultipurposeFlowShopPrecedenceMakespan.Prec; decide⟩
    ⟨by simp [MultipurposeFlowShopPrecedenceMakespan.Prec], by
      unfold MultipurposeFlowShopPrecedenceMakespan.Prec; decide⟩) (by decide),
    fun k a b ha hb => ?_⟩
  have h1 := ha.1
  have h2 := hb.1
  simp [MultipurposeFlowShopPrecedenceMakespan.Prec] at h1 h2
  exact Fin.ext (by omega)

/-- Malformed: no jobs. The feasibility predicate holds vacuously; `WellFormed` rejects it. -/
example : MultipurposeOpenShopOutTreeReleaseMakespanFeasible (1, [[0]], [], [], 0) ∧
    ¬ WellFormed ((1, [[0]], [], [], 0) : MultipurposeFlowShopInTreeReleaseMakespanInstance) := by
  refine ⟨⟨fun j => j.elim0, fun j => j.elim0, ⟨⟨fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0⟩, fun j => j.elim0⟩, fun j => j.elim0, fun j => j.elim0⟩, ?_⟩
  exact fun h => h.2.2.1 rfl

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeOpenShopOutTreeReleaseMakespanDec [true] = false := by
  have h : bitDecode (α := MultipurposeFlowShopInTreeReleaseMakespanInstance) [true] = none := rfl
  simp [multipurposeOpenShopOutTreeReleaseMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeReleaseMakespan
