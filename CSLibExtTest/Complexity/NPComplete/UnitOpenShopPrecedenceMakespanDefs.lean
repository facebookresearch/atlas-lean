/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespan

open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
  (UnitFlowShopPrecedenceMakespanInstance WellFormed Prec
    UnitFlowShopPrecedenceMakespanFeasible)
open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two machines, two unit jobs, the arcs `A`, and the makespan bound `K`. -/
private abbrev twoJobs (A : List (ℕ × ℕ)) (K : ℕ) : UnitFlowShopPrecedenceMakespanInstance :=
  (2, [[1, 1], [1, 1]], A, K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : UnitFlowShopPrecedenceMakespanInstance) :
    unitOpenShopPrecedenceMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitOpenShopPrecedenceMakespanFeasible i := by
  simp [unitOpenShopPrecedenceMakespanDec, bitDecode_bitEncode]

/-- Without arcs no job precedes another. -/
private theorem no_prec {n : ℕ} (a b : Fin n) : ¬ Relation.TransGen (Prec []) a b := by
  intro h
  induction h with
  | single h => simp [Prec] at h
  | tail _ h => simp [Prec] at h

/-- Two unit jobs without arcs are well formed. -/
private theorem twoJobs_wellFormed (K : ℕ) : WellFormed (twoJobs [] K) :=
  ⟨by dsimp only; decide, by dsimp only; unfold UnitFlowShopPrecedenceMakespan.UnitJobs; decide,
    by dsimp only; decide, fun j => no_prec j j⟩

/-- The jobs swap machines: makespan `2`. -/
private theorem twoJobs_two_feasible :
    UnitOpenShopPrecedenceMakespanFeasible (twoJobs [] 2) :=
  ⟨fun k j => (k.1 + j.1) % 2, ⟨by decide, by decide, by unfold Prec; decide⟩, by decide⟩

/-- Machine `0` starts its two operations at different times, so one ends at `2` or later. -/
private theorem twoJobs_one_infeasible :
    ¬ UnitOpenShopPrecedenceMakespanFeasible (twoJobs [] 1) := by
  rintro ⟨σ, ⟨hmach, -, -⟩, hK⟩
  have hne : σ 0 0 ≠ σ 0 1 := fun h => absurd (hmach 0 h) (by decide)
  have a := hK 0 0
  have b := hK 0 1
  change σ 0 0 + 1 ≤ 1 at a
  change σ 0 1 + 1 ≤ 1 at b
  omega

/-- The open shop beats the flow shop: no flow-shop schedule of the two jobs has makespan `2`,
since the job started second on machine `0` reaches machine `1` at `2` or later. -/
example : ¬ UnitFlowShopPrecedenceMakespanFeasible (twoJobs [] 2) := by
  rintro ⟨σ, ⟨hmach, hflow, -⟩, hK⟩
  have hne : σ 0 0 ≠ σ 0 1 := fun h => absurd (hmach 0 h) (by decide)
  have f0 := hflow 0 (by decide) 0
  have f1 := hflow 0 (by decide) 1
  have a := hK 1 0
  have b := hK 1 1
  change σ 0 0 + 1 ≤ σ 1 0 at f0
  change σ 0 1 + 1 ≤ σ 1 1 at f1
  change σ 1 0 + 1 ≤ 2 at a
  change σ 1 1 + 1 ≤ 2 at b
  omega

/-- An arc delays every operation of its head: with `0 → 1` job `0` ends at `2` or later, and
job `1` starts after it, beyond the bound `2`. -/
example : ¬ UnitOpenShopPrecedenceMakespanFeasible (twoJobs [(0, 1)] 2) := by
  rintro ⟨σ, ⟨-, hjob, hprec⟩, hK⟩
  have hne : σ 0 0 ≠ σ 1 0 := fun h => absurd (hjob 0 h) (by decide)
  have p0 := hprec 0 1 (by unfold Prec; decide) 0 0
  have p1 := hprec 0 1 (by unfold Prec; decide) 1 0
  have b := hK 0 1
  change σ 0 0 + 1 ≤ σ 0 1 at p0
  change σ 1 0 + 1 ≤ σ 0 1 at p1
  change σ 0 1 + 1 ≤ 2 at b
  omega

/-- The decision problem accepts the encoding of `twoJobs [] 2`. -/
example : unitOpenShopPrecedenceMakespanDec (bitEncode (twoJobs [] 2)) = true := by
  simp [unitOpenShopPrecedenceMakespanDec, bitDecode_bitEncode, twoJobs_wellFormed,
    twoJobs_two_feasible]

/-- It rejects the encoding of the well-formed instance `twoJobs [] 1`. -/
example : WellFormed (twoJobs [] 1) ∧
    unitOpenShopPrecedenceMakespanDec (bitEncode (twoJobs [] 1)) = false :=
  ⟨twoJobs_wellFormed 1, by
    simp [unitOpenShopPrecedenceMakespanDec, bitDecode_bitEncode, twoJobs_one_infeasible]⟩

/-- Malformed but feasible: the schedule does not read processing times, so a job with
operations of length `2` fits makespan `2`; the decision problem rejects it only through
`WellFormed`. -/
example : UnitOpenShopPrecedenceMakespanFeasible (2, [[2, 2]], [], 2) ∧
    unitOpenShopPrecedenceMakespanDec
      (bitEncode ((2, [[2, 2]], [], 2) : UnitFlowShopPrecedenceMakespanInstance)) = false := by
  have hw : ¬ WellFormed ((2, [[2, 2]], [], 2) : UnitFlowShopPrecedenceMakespanInstance) :=
    fun h => absurd ((h.2.1 [2, 2] (by decide)).2 2 (by decide)) (by decide)
  refine ⟨⟨fun k _ => k.1, ⟨by decide, by decide, by unfold Prec; decide⟩, by decide⟩, ?_⟩
  simp [unitOpenShopPrecedenceMakespanDec, bitDecode_bitEncode, hw]

/-- Malformed: no machines, or an arc naming a missing job. -/
example : ¬ WellFormed ((0, [[]], [], 1) : UnitFlowShopPrecedenceMakespanInstance) ∧
    ¬ WellFormed (twoJobs [(0, 2)] 3) :=
  ⟨fun h => absurd h.1 (by decide), fun h => absurd (h.2.2.1 (0, 2) (by decide)).2 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitOpenShopPrecedenceMakespanDec [true] = false := by
  have h : bitDecode (α := UnitFlowShopPrecedenceMakespanInstance) [true] = none := rfl
  simp [unitOpenShopPrecedenceMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespan
