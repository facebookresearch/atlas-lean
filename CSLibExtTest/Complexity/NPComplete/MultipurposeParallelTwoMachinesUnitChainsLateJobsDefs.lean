/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobsDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobs

open MultiPurposeJobShopThreeJobs (Operation opLength IsMPMJobShopSchedule)
open MultipurposeParallelTwoMachinesUnitChainsMakespan
  (MultipurposeParallelTwoMachinesUnitChainsMakespanInstance)
open UnitFlowShopPrecedenceMakespan (Prec)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeParallelTwoMachinesUnitChainsLateJobsInstance) :
    multipurposeParallelTwoMachinesUnitChainsLateJobsDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible i := by
  simp [multipurposeParallelTwoMachinesUnitChainsLateJobsDec, bitDecode_bitEncode]

/-- No pairs give no precedence cycle. -/
private theorem precWellFormed_nil (n : ℕ) : UnitFlowShopPrecedenceMakespan.PrecWellFormed n [] :=
  ⟨by simp, fun j h => by
    obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
    simp [UnitFlowShopPrecedenceMakespan.Prec] at hc⟩

/-- No pairs give no path of pairs. -/
private theorem not_transGen_nil {n : ℕ} (x y : Fin n) :
    ¬ Relation.TransGen (UnitFlowShopPrecedenceMakespan.Prec []) x y := fun h => by
  obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
  simp [UnitFlowShopPrecedenceMakespan.Prec] at hc

/-- Two machines, two unit jobs both eligible on machine `1`, no pairs, the bound `K` on the
number of late jobs, and the due dates `ds`. -/
private abbrev two (K : ℕ) (ds : List ℕ) :
    MultipurposeParallelTwoMachinesUnitChainsLateJobsInstance :=
  (((2, [[(1, [1])], [(1, [1])]], K), []), ds)

/-- `two K [d₀, d₁]` is well formed. -/
private theorem two_wellFormed (K d₀ d₁ : ℕ) : WellFormed (two K [d₀, d₁]) := by
  refine ⟨⟨?_, ?_, precWellFormed_nil 2, fun _ a _ h _ => absurd h.1 (not_transGen_nil _ a),
    fun _ a _ h _ => absurd h.1 (not_transGen_nil a _)⟩, rfl⟩
  · dsimp only [two, MultiPurposeJobShopThreeJobs.MPMWellFormed]; decide
  · dsimp only [two]; decide

/-- Jobs at `0` and `1` meet the due dates `1` and `2`: no job is late. -/
private theorem onTime_feasible :
    MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible (two 0 [1, 2]) :=
  ⟨fun _ => 1, fun t => t.1, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide, by
    simp [Prec], by unfold opLength; decide⟩

/-- The operation of job `0` in `two 0 [1, 1]`. -/
private abbrev op0 : Operation (two 0 [1, 1]).1.1 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩

/-- The operation of job `1` in `two 0 [1, 1]`. -/
private abbrev op1 : Operation (two 0 [1, 1]).1.1 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩

/-- Both jobs are due at `1` on the one machine `1`, so one of them is late. -/
private theorem late_infeasible :
    ¬ MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible (two 0 [1, 1]) := by
  rintro ⟨a, σ, ⟨ha, hd, -⟩, -, hK⟩
  have hl : ∀ t, opLength (two 0 [1, 1]).1.1 t = 1 := by unfold opLength; decide
  have a0 : a op0 = 1 := by simpa [MultiPurposeJobShopThreeJobs.eligible] using ha op0
  have a1 : a op1 = 1 := by simpa [MultiPurposeJobShopThreeJobs.eligible] using ha op1
  have h := hd op0 op1 (by decide) (a0.trans a1.symm) (by rw [hl]; decide) (by rw [hl]; decide)
  change _ ≤ 0 at hK
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hK
  have k0 := hK (Finset.mem_univ op0)
  have k1 := hK (Finset.mem_univ op1)
  rw [hl] at k0 k1
  rw [hl, hl] at h
  change ¬ 1 < _ at k0 k1
  omega

/-- The decision problem accepts the encoding of `two 0 [1, 2]`. -/
example : multipurposeParallelTwoMachinesUnitChainsLateJobsDec (bitEncode (two 0 [1, 2])) =
    true := by
  simp [multipurposeParallelTwoMachinesUnitChainsLateJobsDec, bitDecode_bitEncode, two_wellFormed,
    onTime_feasible]

/-- It rejects the encoding of the well-formed instance `two 0 [1, 1]`. -/
example : WellFormed (two 0 [1, 1]) ∧
    multipurposeParallelTwoMachinesUnitChainsLateJobsDec (bitEncode (two 0 [1, 1])) = false :=
  ⟨two_wellFormed _ _ _, by
    simp [multipurposeParallelTwoMachinesUnitChainsLateJobsDec, bitDecode_bitEncode,
      late_infeasible]⟩

/-- With the bound `1` one late job is allowed. -/
example : MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible (two 1 [1, 1]) :=
  ⟨fun _ => 1, fun t => t.1, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide, by
    simp [Prec], by unfold opLength; decide⟩

/-- Malformed: no due dates. A missing due date reads as `0` (`getD`), so with the bound `2`
the feasibility predicate alone accepts the instance. -/
example : MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible (two 2 []) ∧
    ¬ WellFormed (two 2 []) := by
  refine ⟨⟨fun _ => 1, fun t => t.1, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide, by
    simp [Prec], by unfold opLength; decide⟩, fun h => absurd h.2 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeParallelTwoMachinesUnitChainsLateJobsDec [true] = false := by
  have h : bitDecode (α := MultipurposeParallelTwoMachinesUnitChainsLateJobsInstance) [true] =
      none := rfl
  simp [multipurposeParallelTwoMachinesUnitChainsLateJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobs
