/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespanDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespan

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec UnitJobs)
open MultiprocessorTaskFlowShopPrecedenceMakespan
  (MultiprocessorTaskFlowShopPrecedenceMakespanInstance WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MultiprocessorTaskFlowShopPrecedenceMakespanInstance) :
    multiprocessorTaskOpenShopPrecedenceMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiprocessorTaskOpenShopPrecedenceMakespanFeasible i := by
  simp [multiprocessorTaskOpenShopPrecedenceMakespanDec, bitDecode_bitEncode]

/-- A job completes no earlier than the end of any of its operations. -/
private theorem le_completion {n r : ℕ} (p σ : Fin n → Fin r → ℕ) (j : Fin n) (s : Fin r) :
    σ j s + p j s ≤ completionTime p σ j :=
  Finset.le_sup (f := fun s => σ j s + p j s) (Finset.mem_univ s)

/-- One job with a unit operation on machine `0` and one on machine `1`, bound `K`. -/
private abbrev twoOps (K : ℕ) : MultiprocessorTaskFlowShopPrecedenceMakespanInstance :=
  (2, [[0], [1]], [[1, 1]], [], K)

/-- The two-operation job is well formed. -/
private theorem twoOps_wellFormed (K : ℕ) : WellFormed (twoOps K) :=
  ⟨by unfold StagesWellFormed; dsimp only; decide, by unfold UnitJobs; dsimp only; decide,
    ⟨by simp, fun j h => by
      obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.1 h
      simp [Prec] at hb⟩⟩

/-- The two operations run at `1` and `0` (open shop: any order), completing by `2`:
accepted. -/
example : multiprocessorTaskOpenShopPrecedenceMakespanDec (bitEncode (twoOps 2)) = true := by
  have hf : MultiprocessorTaskOpenShopPrecedenceMakespanFeasible (twoOps 2) := by
    refine ⟨![![1, 0]], ⟨⟨fun i s s' hne => ?_, fun i s i' s' hne hk => ?_⟩,
      by unfold Prec completionTime; decide⟩, by unfold completionTime; decide⟩
    · fin_cases i
      fin_cases s <;> fin_cases s' <;> first | exact absurd rfl hne | decide
    · fin_cases i; fin_cases i'
      fin_cases s <;> fin_cases s' <;> first | exact absurd rfl hne | decide
  simp [multiprocessorTaskOpenShopPrecedenceMakespanDec, bitDecode_bitEncode,
    twoOps_wellFormed, hf]

/-- The two unit operations of one job may not overlap, even on different machines, so they
need `2 > 1` time units. -/
private theorem twoOps_one_infeasible :
    ¬ MultiprocessorTaskOpenShopPrecedenceMakespanFeasible (twoOps 1) := by
  rintro ⟨σ, ⟨⟨hjob, -⟩, -⟩, h⟩
  have c0 := (le_completion (fun _ _ => 1) σ ⟨0, by decide⟩ ⟨0, by decide⟩).trans (h ⟨0, by decide⟩)
  have c1 := (le_completion (fun _ _ => 1) σ ⟨0, by decide⟩ ⟨1, by decide⟩).trans (h ⟨0, by decide⟩)
  have hd := hjob ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  simp at c0 c1 hd
  omega

/-- The decision problem rejects the well-formed two-operation job with `K = 1`. -/
example : WellFormed (twoOps 1) ∧
    multiprocessorTaskOpenShopPrecedenceMakespanDec (bitEncode (twoOps 1)) = false :=
  ⟨twoOps_wellFormed 1, by
    simp [multiprocessorTaskOpenShopPrecedenceMakespanDec, bitDecode_bitEncode,
      twoOps_one_infeasible]⟩

/-- With the arc `0 → 1` between two one-operation jobs on different machines, job `1` waits
for job `0`, so they need `2 > 1` time units. -/
example : ¬ MultiprocessorTaskOpenShopPrecedenceMakespanFeasible
    ((2, [[0]], [[1], [1]], [(0, 1)], 1) :
      MultiprocessorTaskFlowShopPrecedenceMakespanInstance) := by
  rintro ⟨σ, ⟨-, hprec⟩, h⟩
  have c0 := le_completion (fun _ _ => 1) σ ⟨0, by decide⟩ ⟨0, by decide⟩
  have p := hprec ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Prec]) ⟨0, by decide⟩
  have c1 := (le_completion (fun _ _ => 1) σ ⟨1, by decide⟩ ⟨0, by decide⟩).trans (h ⟨1, by decide⟩)
  simp at c0 p c1
  omega

/-- Processing time `2` is malformed: the schedule counts every operation as unit time. -/
example : ¬ WellFormed ((1, [[0]], [[2]], [], 1) :
    MultiprocessorTaskFlowShopPrecedenceMakespanInstance) := by
  rintro ⟨-, h, -⟩
  exact absurd h (by unfold UnitJobs; decide)

/-- A machine index outside `0, …, m - 1` is malformed. -/
example : ¬ WellFormed ((1, [[1]], [[1]], [], 1) :
    MultiprocessorTaskFlowShopPrecedenceMakespanInstance) := by
  rintro ⟨h, -⟩
  exact absurd h (by unfold StagesWellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiprocessorTaskOpenShopPrecedenceMakespanDec [true] = false := by
  have h : bitDecode (α := MultiprocessorTaskFlowShopPrecedenceMakespanInstance) [true] = none :=
    rfl
  simp [multiprocessorTaskOpenShopPrecedenceMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespan
