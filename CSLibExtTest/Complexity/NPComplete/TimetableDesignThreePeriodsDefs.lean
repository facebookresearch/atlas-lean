/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TimetableDesignThreePeriodsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.TimetableDesignThreePeriods

open MetaMathlibExt.Complexity.NPComplete.TimetableDesign
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : TimetableDesignInstance) :
    timetableDesignThreePeriodsDec (bitEncode i) = true ↔
      RestrictedWellFormed i ∧ TimetableDesignFeasible i := by
  simp [timetableDesignThreePeriodsDec, bitDecode_bitEncode]

/-- Three periods, one craftsman available only in period `0`, `n` tasks available in every
period, each needing one period of the craftsman. -/
private abbrev tasks (n : ℕ) : TimetableDesignInstance :=
  (3, 1, n, [[0]], List.replicate n [0, 1, 2], [List.replicate n 1])

/-- With one task, the craftsman works on it in period `0`. -/
private theorem tasks_one_feasible : TimetableDesignFeasible (tasks 1) :=
  ⟨fun _ _ h => decide ((h : ℕ) = 0), by decide, by decide, by decide, by decide⟩

/-- With two tasks, both would need the craftsman in period `0`, his only available period, but
he works on one task at a time. -/
private theorem tasks_two_infeasible : ¬ TimetableDesignFeasible (tasks 2) := by
  rintro ⟨f, havail, hone, -, hR⟩
  have hon : ∀ t, f ⟨0, by decide⟩ t ⟨0, by decide⟩ = true := fun t => by
    have h := hR ⟨0, by decide⟩ t
    have ht : ([[1, 1]].getD 0 []).getD t 0 = 1 := by fin_cases t <;> rfl
    change _ = ([[1, 1]].getD 0 []).getD t 0 at h
    rw [ht, Finset.card_eq_one] at h
    obtain ⟨p, hp⟩ := h
    have hmem := Finset.mem_singleton_self p
    rw [← hp, Finset.mem_filter] at hmem
    have hp0 := (havail _ _ _ hmem.2).1
    simp only [List.getD_cons_zero, List.mem_singleton] at hp0
    rw [show p = ⟨0, by decide⟩ from Fin.ext hp0] at hmem
    exact hmem.2
  exact absurd (hone _ _ ⟨0, by decide⟩ ⟨1, by decide⟩ (hon _) (hon _)) (by decide)

/-- The decision problem accepts the encoding of `tasks 1`. -/
example : timetableDesignThreePeriodsDec (bitEncode (tasks 1)) = true := by
  have hw : RestrictedWellFormed (tasks 1) := by unfold RestrictedWellFormed WellFormed; decide
  simp [timetableDesignThreePeriodsDec, bitDecode_bitEncode, hw, tasks_one_feasible]

/-- It rejects the encoding of the well-formed instance `tasks 2`. -/
example : RestrictedWellFormed (tasks 2) ∧
    timetableDesignThreePeriodsDec (bitEncode (tasks 2)) = false := by
  refine ⟨by unfold RestrictedWellFormed WellFormed; decide, ?_⟩
  simp [timetableDesignThreePeriodsDec, bitDecode_bitEncode, tasks_two_infeasible]

/-- Malformed: a task available only in period `0`. It is a feasible TIMETABLE DESIGN instance,
so the restriction is what rejects it. -/
example : TimetableDesignFeasible (3, 1, 1, [[0]], [[0]], [[1]]) ∧
    ¬ RestrictedWellFormed (3, 1, 1, [[0]], [[0]], [[1]]) ∧
    timetableDesignThreePeriodsDec
      (bitEncode ((3, 1, 1, [[0]], [[0]], [[1]]) : TimetableDesignInstance)) = false := by
  have hw : ¬ RestrictedWellFormed (3, 1, 1, [[0]], [[0]], [[1]]) := by
    unfold RestrictedWellFormed WellFormed; decide
  refine ⟨⟨fun _ _ h => decide ((h : ℕ) = 0), by decide, by decide, by decide, by decide⟩, hw,
    ?_⟩
  simp [timetableDesignThreePeriodsDec, bitDecode_bitEncode, hw]

/-- Malformed: two periods instead of three, a requirement `2`, and an ill-formed parent
instance (a missing requirement row). -/
example : ¬ RestrictedWellFormed (2, 1, 1, [[0]], [[0, 1]], [[1]]) ∧
    ¬ RestrictedWellFormed (3, 1, 1, [[0, 1]], [[0, 1, 2]], [[2]]) ∧
    ¬ RestrictedWellFormed (3, 1, 1, [[0]], [[0, 1, 2]], []) := by
  unfold RestrictedWellFormed WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : timetableDesignThreePeriodsDec [true] = false := by
  have h : bitDecode (α := TimetableDesignInstance) [true] = none := rfl
  simp [timetableDesignThreePeriodsDec, h]

end MetaMathlibExt.Complexity.NPComplete.TimetableDesignThreePeriods
