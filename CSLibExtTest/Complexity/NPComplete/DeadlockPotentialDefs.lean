/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DeadlockPotentialDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.DeadlockPotential

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : DeadlockPotentialInstance) :
    deadlockPotentialDec (bitEncode i) = true ↔ WellFormed i ∧ DeadlockPotentialFeasible i := by
  simp [deadlockPotentialDec, bitDecode_bitEncode]

/-- Two resources of bound `1`; process `0` takes resource `0`, then `1`, then frees both;
process `1` takes them in the opposite order; nothing has run yet. -/
private abbrev crossed : DeadlockPotentialInstance :=
  ([1, 1], [[[(1, 0), (0, 0)], [(0, 0), (1, 0)], [(0, 1), (0, 1)]],
    [[(0, 0), (1, 0)], [(1, 0), (0, 0)], [(0, 1), (0, 1)]]], [])

/-- A step `(a, b)` changes the allocation by `a - b`, and `usage` adds the steps run so far:
after process `0` and process `1` each take one step, both resources are in use. -/
example : alloc crossed 0 2 0 = -1 ∧ usage crossed [0, 1] 2 0 = 1 ∧
    usage crossed [0, 1] 2 1 = 1 ∧ usage crossed [0, 1] 1 1 = 0 := by
  decide

/-- After one step of each process, each waits for the resource the other holds. -/
example : deadlockPotentialDec (bitEncode crossed) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed IsLegal; decide, [0, 1], by
    unfold IsDeadlocked IsLegal; decide⟩

/-- One resource of bound `1` and one process that takes it and frees it. -/
private abbrev alone : DeadlockPotentialInstance := ([1], [[[(1, 0)], [(0, 1)]]], [])

/-- A single process is never blocked: it has run at most one step, and its next step fits. -/
private theorem alone_infeasible : ¬ DeadlockPotentialFeasible alone := by
  rintro ⟨T, ⟨hp, -, -⟩, ⟨p, hp1, hunf⟩, hblock⟩
  obtain rfl : p = 0 := by change p < 1 at hp1; omega
  have hrep : [] ++ T = List.replicate T.length 0 := List.eq_replicate_iff.mpr
    ⟨by simp, fun a ha => by have := hp a ha; change a < 1 at this; omega⟩
  have hc : (([] : List ℕ) ++ T).count 0 = T.length := by rw [hrep]; simp
  change _ < 2 at hunf
  rw [hc] at hunf
  rw [hrep] at hblock
  obtain ⟨j, hj, hb⟩ := hblock 0 (by decide) (by rw [List.count_replicate_self]; exact hunf)
  obtain rfl : j = 0 := by change j < 1 at hj; omega
  interval_cases h : T.length <;> revert hb <;> decide

/-- The decision problem rejects the well-formed single process. -/
example : WellFormed alone ∧ deadlockPotentialDec (bitEncode alone) = false :=
  ⟨by unfold WellFormed IsLegal; decide,
    by simp [deadlockPotentialDec, bitDecode_bitEncode, alone_infeasible]⟩

/-- The deadlock is reached from the history `[0, 1]` too, but a history that already exceeds
a bound is malformed. -/
example : DeadlockPotentialFeasible (crossed.1, crossed.2.1, [0, 1]) ∧
    ¬ WellFormed ((crossed.1, crossed.2.1, [0, 0, 1]) : DeadlockPotentialInstance) := by
  refine ⟨⟨[], by unfold IsDeadlocked IsLegal; decide⟩, ?_⟩
  unfold WellFormed IsLegal; decide

/-- Malformed: a step vector that does not cover both resources. -/
example : ¬ WellFormed (([1, 1], [[[(1, 0)]]], []) : DeadlockPotentialInstance) := by
  unfold WellFormed IsLegal; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : deadlockPotentialDec [true] = false := by
  have h : bitDecode (α := DeadlockPotentialInstance) [true] = none := rfl
  simp [deadlockPotentialDec, h]

end MetaMathlibExt.Complexity.NPComplete.DeadlockPotential
