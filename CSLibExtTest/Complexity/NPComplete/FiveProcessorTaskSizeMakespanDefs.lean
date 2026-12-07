/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespanDefs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespan

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open RCPSP (RCPSPInstance RCPSPFeasible)

/-- Two unit tasks of sizes `a` and `b` on five processors, no precedence pairs, makespan
bound `D`. -/
private abbrev twoTasks (a b D : ℕ) : RCPSPInstance := ([(1, a), (1, b)], [], 5, D)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : RCPSPInstance) :
    fiveProcessorTaskSizeMakespanDec (bitEncode i) = true ↔ WellFormed i ∧ RCPSPFeasible i := by
  simp [fiveProcessorTaskSizeMakespanDec, bitDecode_bitEncode]

/-- At any time the tasks of `twoTasks 3 2 1` use at most `3 + 2 = 5` processors. -/
private theorem sum_le_five (active : List ℕ) (hnd : active.Nodup)
    (hlt : ∀ j ∈ active, j < 2) :
    (active.map fun j => ((twoTasks 3 2 1).1.getD j (0, 0)).2).sum ≤ 5 := by
  rw [← List.sum_toFinset _ hnd]
  calc ∑ j ∈ active.toFinset, ((twoTasks 3 2 1).1.getD j (0, 0)).2
      ≤ ∑ j ∈ Finset.range 2, ((twoTasks 3 2 1).1.getD j (0, 0)).2 :=
        Finset.sum_le_sum_of_subset fun j hj => by
          simpa using hlt j (List.mem_toFinset.mp hj)
    _ = 5 := by decide

/-- Sizes `3` and `2` fit the five processors together at time `0`. -/
private theorem twoTasks_feasible : RCPSPFeasible (twoTasks 3 2 1) := by
  refine ⟨[0, 0], rfl, by decide, by simp, fun t _ h => ?_⟩
  obtain ⟨active, hnd, hact, hsum⟩ := h
  have := sum_le_five active hnd fun j hj => (hact j hj).1
  change 5 < _ at hsum
  omega

/-- With bound `1` both tasks of size `3` run at time `0`, needing `6` processors. -/
private theorem twoTasks_infeasible : ¬ RCPSPFeasible (twoTasks 3 3 1) := by
  rintro ⟨start, hlen, hD, -, hcap⟩
  have h0 := hD 0 (by decide)
  have h1 := hD 1 (by decide)
  change start.getD 0 0 + 1 ≤ 1 at h0
  change start.getD 1 0 + 1 ≤ 1 at h1
  refine hcap 0 (by decide) ⟨[0, 1], by decide, fun j hj => ?_, by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · exact ⟨by decide, by omega, by change 0 < start.getD 0 0 + 1; omega⟩
  · exact ⟨by decide, by omega, by change 0 < start.getD 1 0 + 1; omega⟩

/-- The decision problem accepts the encoding of the tasks of sizes `3` and `2`. -/
example : fiveProcessorTaskSizeMakespanDec (bitEncode (twoTasks 3 2 1)) = true := by
  have hw : WellFormed (twoTasks 3 2 1) :=
    ⟨fun p hp => absurd hp (by simp), rfl, rfl, by decide⟩
  simp [fiveProcessorTaskSizeMakespanDec, bitDecode_bitEncode, hw, twoTasks_feasible]

/-- It rejects the encoding of the well-formed instance with two tasks of size `3`. -/
example : WellFormed (twoTasks 3 3 1) ∧
    fiveProcessorTaskSizeMakespanDec (bitEncode (twoTasks 3 3 1)) = false := by
  refine ⟨⟨fun p hp => absurd hp (by simp), rfl, rfl, by decide⟩, ?_⟩
  simp [fiveProcessorTaskSizeMakespanDec, bitDecode_bitEncode, twoTasks_infeasible]

/-- Malformed but feasible: a resource capacity of four does not meet the five-processor
restriction, although a task of size `1` fits it. -/
example : RCPSPFeasible ([(1, 1)], [], 4, 1) ∧
    fiveProcessorTaskSizeMakespanDec (bitEncode (([(1, 1)], [], 4, 1) : RCPSPInstance)) =
      false := by
  have hw : ¬ WellFormed (([(1, 1)], [], 4, 1) : RCPSPInstance) :=
    fun h => absurd h.2.2.1 (by decide)
  refine ⟨⟨[0], rfl, by decide, by simp, fun t _ h => ?_⟩, ?_⟩
  · obtain ⟨active, hnd, hact, hsum⟩ := h
    have hsub : active ⊆ [0] := fun j hj => by simpa using (hact j hj).1
    have hle : (active.map fun j => (([(1, 1)] : List (ℕ × ℕ)).getD j (0, 0)).2).sum ≤ 1 := by
      rw [← List.sum_toFinset _ hnd]
      calc ∑ j ∈ active.toFinset, (([(1, 1)] : List (ℕ × ℕ)).getD j (0, 0)).2
          ≤ ∑ j ∈ Finset.range 1, (([(1, 1)] : List (ℕ × ℕ)).getD j (0, 0)).2 :=
            Finset.sum_le_sum_of_subset fun j hj => by
              simpa using hsub (List.mem_toFinset.mp hj)
        _ = 1 := by decide
    change 4 < (active.map fun j => (([(1, 1)] : List (ℕ × ℕ)).getD j (0, 0)).2).sum at hsum
    omega
  · simp [fiveProcessorTaskSizeMakespanDec, bitDecode_bitEncode, hw]

/-- Malformed: a precedence pair, although the RCPSP parent allows it; a task of size `6`; or a
task of length `0`. -/
example : RCPSP.WellFormed (([(1, 1), (1, 1)], [(0, 1)], 5, 2) : RCPSPInstance) ∧
    ¬ WellFormed (([(1, 1), (1, 1)], [(0, 1)], 5, 2) : RCPSPInstance) ∧
    ¬ WellFormed (([(1, 6)], [], 5, 1) : RCPSPInstance) ∧
    ¬ WellFormed (([(0, 1)], [], 5, 1) : RCPSPInstance) := by
  refine ⟨fun p hp => ?_, fun h => absurd h.2.1 (by decide), ?_, ?_⟩
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨by decide, by decide, by decide, [0, 1], by decide, by decide⟩
  · exact fun h => absurd (h.2.2.2 (1, 6) (by decide)).2.2 (by decide)
  · exact fun h => absurd (h.2.2.2 (0, 1) (by decide)).1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : fiveProcessorTaskSizeMakespanDec [true] = false := by
  have h : bitDecode (α := RCPSPInstance) [true] = none := rfl
  simp [fiveProcessorTaskSizeMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespan
