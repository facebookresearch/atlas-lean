/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.InTreeUnitParallelBatchingReleaseMakespanDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.InTreeUnitParallelBatchingReleaseMakespan

open MetaMathlibExt.Complexity.NPComplete.ParallelMachinesInTreeReleaseMakespan
  (ParallelMachinesInTreeReleaseMakespanInstance ParallelMachinesInTreeReleaseMakespanFeasible
    releaseDate)
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
  (Task Prec running taskLength)
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingOpposingForests
  (ImmediatePredecessor)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ParallelMachinesInTreeReleaseMakespanInstance) :
    inTreeUnitParallelBatchingReleaseMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ ParallelMachinesInTreeReleaseMakespanFeasible i := by
  simp [inTreeUnitParallelBatchingReleaseMakespanDec, bitDecode_bitEncode]

/-- Two unit jobs with no precedence, batch capacity `b`, bound `K`, both released at `0`. -/
private abbrev pair (b K : ℕ) : ParallelMachinesInTreeReleaseMakespanInstance :=
  (([1, 1], b, [], K), [0, 0])

/-- Two unordered jobs with positive capacity and bound are well formed for the parent. -/
private theorem pair_parent (b K : ℕ) (hb : 0 < b) (hK : 0 < K) :
    ParallelMachinesInTreeReleaseMakespan.WellFormed (pair b K) :=
  ⟨⟨by dsimp only; decide, hb, by dsimp only; decide,
    { irrefl := fun a h => by simp [Prec] at h, trans := fun a b c h => by simp [Prec] at h },
    hK⟩, by dsimp only; decide, fun t a b h => by simp [ImmediatePredecessor, Prec] at h⟩

/-- At most one job runs at any time when the jobs start at `0` and `1`. -/
private theorem staggered (u : ℕ) :
    (running (pair 1 2).1 ![0, 1] u).card ≤ (pair 1 2).1.2.1 := by
  by_cases hu : u ≤ 1
  · interval_cases u <;> decide
  · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ => ?_)).trans_le
      (Nat.zero_le _)
    fin_cases t <;> simp [taskLength] <;> omega

/-- With capacity `1 < 2` the jobs run in batches at `0` and `1`, within `K = 2`: accepted. -/
example : inTreeUnitParallelBatchingReleaseMakespanDec (bitEncode (pair 1 2)) = true := by
  have hw : WellFormed (pair 1 2) := ⟨pair_parent 1 2 (by decide) (by decide), by decide⟩
  have hf : ParallelMachinesInTreeReleaseMakespanFeasible (pair 1 2) :=
    ⟨![0, 1], staggered, fun t => by fin_cases t <;> simp [releaseDate],
      fun t t' h => by simp [Prec] at h, fun t => by fin_cases t <;> simp [taskLength]⟩
  simp [inTreeUnitParallelBatchingReleaseMakespanDec, bitDecode_bitEncode, hw, hf]

/-- With capacity `1` and `K = 1` both jobs must run at time `0`, two in one batch. -/
private theorem pair_one_infeasible :
    ¬ ParallelMachinesInTreeReleaseMakespanFeasible (pair 1 1) := by
  rintro ⟨σ, hcap, -, -, hK⟩
  have h0 := hK ⟨0, by decide⟩
  have h1 := hK ⟨1, by decide⟩
  simp [taskLength] at h0 h1
  have := hcap 0
  have hall : running (pair 1 1).1 σ 0 = Finset.univ := by
    ext t; fin_cases t <;> simp [running, taskLength, h0, h1]
  rw [hall] at this
  simp at this

/-- The decision problem rejects the well-formed pair with capacity `1` and `K = 1`. -/
example : WellFormed (pair 1 1) ∧
    inTreeUnitParallelBatchingReleaseMakespanDec (bitEncode (pair 1 1)) = false :=
  ⟨⟨pair_parent 1 1 (by decide) (by decide), by decide⟩,
    by simp [inTreeUnitParallelBatchingReleaseMakespanDec, bitDecode_bitEncode,
      pair_one_infeasible]⟩

/-- The batch capacity `b` is encoded as `m = b`: with `b = 2` both jobs fit one batch and the
parent accepts `K = 1`, but the restriction needs `b < n = 2`. -/
example : ParallelMachinesInTreeReleaseMakespan.WellFormed (pair 2 1) ∧
    ParallelMachinesInTreeReleaseMakespanFeasible (pair 2 1) ∧ ¬ WellFormed (pair 2 1) := by
  refine ⟨pair_parent 2 1 (by decide) (by decide), ⟨fun _ => 0, fun u => ?_,
    fun t => by fin_cases t <;> simp [releaseDate], fun t t' h => by simp [Prec] at h,
    fun t => by fin_cases t <;> simp [taskLength]⟩, fun h => absurd h.2 (by decide)⟩
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- A missing release date reads as `0`, so one listed date is feasible; it is malformed. -/
example : ParallelMachinesInTreeReleaseMakespanFeasible (([1, 1], 1, [], 2), [0]) ∧
    ¬ WellFormed ((([1, 1], 1, [], 2), [0]) : ParallelMachinesInTreeReleaseMakespanInstance) :=
  ⟨⟨![0, 1], staggered, fun t => by fin_cases t <;> simp [releaseDate],
    fun t t' h => by simp [Prec] at h, fun t => by fin_cases t <;> simp [taskLength]⟩,
    fun h => absurd h.1.2.1 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : inTreeUnitParallelBatchingReleaseMakespanDec [true] = false := by
  have h : bitDecode (α := ParallelMachinesInTreeReleaseMakespanInstance) [true] = none := rfl
  simp [inTreeUnitParallelBatchingReleaseMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.InTreeUnitParallelBatchingReleaseMakespan
