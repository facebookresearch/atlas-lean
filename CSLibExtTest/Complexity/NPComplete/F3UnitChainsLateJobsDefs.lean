/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.F3UnitChainsLateJobsDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : F3UnitChainsLateJobsInstance) :
    f3UnitChainsLateJobsDec (bitEncode i) = true ↔
      WellFormed i ∧ F3UnitChainsLateJobsFeasible i := by
  simp [f3UnitChainsLateJobsDec, bitDecode_bitEncode]

/-- Arcs that all go from a smaller to a larger job form no cycle. -/
private theorem acyclic_of_increasing (chains : List (ℕ × ℕ)) (h : ∀ a ∈ chains, a.1 < a.2)
    (i : ℕ) : ¬ Relation.TransGen (fun i j => (i, j) ∈ chains) i i := by
  intro hc
  have key : ∀ a b, Relation.TransGen (fun i j => (i, j) ∈ chains) a b → a < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact lt_irrefl _ (key _ _ hc)

/-- No arcs form chains on any number of jobs. -/
private theorem chains_nil (n : ℕ) : ChainsWellFormed n [] :=
  ⟨List.nodup_nil, by simp, by simp, by simp, acyclic_of_increasing _ (by simp)⟩

/-- The single arc `0 → 1` forms a chain on two jobs. -/
private theorem chains_arc : ChainsWellFormed 2 [(0, 1)] :=
  ⟨by decide, by decide, by decide, by decide, acyclic_of_increasing _ (by decide)⟩


/-- One job with due date `3` runs at times `0, 1, 2` and completes on time: accepted with
`K = 0`. -/
example : f3UnitChainsLateJobsDec (bitEncode (([3], [], 0) : F3UnitChainsLateJobsInstance)) =
    true := by
  have hf : F3UnitChainsLateJobsFeasible ([3], [], 0) :=
    ⟨![![0, 1, 2]], by unfold IsSchedule; decide, by decide⟩
  simp [f3UnitChainsLateJobsDec, bitDecode_bitEncode, WellFormed, chains_nil, hf]

/-- One job completes at time `3` at the earliest, after its due date `2`. -/
private theorem one_late : ¬ F3UnitChainsLateJobsFeasible ([2], [], 0) := by
  rintro ⟨S, hS, hc⟩
  have h0 := hS.1 ⟨0, by decide⟩
  have hl := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 hc))
    (Finset.mem_univ ⟨0, by decide⟩)
  simp at h0 hl
  omega

/-- The decision problem rejects the well-formed one-job instance with due date `2` and
`K = 0`. -/
example : WellFormed (([2], [], 0) : F3UnitChainsLateJobsInstance) ∧
    f3UnitChainsLateJobsDec (bitEncode (([2], [], 0) : F3UnitChainsLateJobsInstance)) = false :=
  ⟨chains_nil 1, by simp [f3UnitChainsLateJobsDec, bitDecode_bitEncode, one_late]⟩

/-- Without a chain two jobs with due dates `3` and `4` both finish on time. -/
example : F3UnitChainsLateJobsFeasible ([3, 4], [], 0) :=
  ⟨![![0, 1, 2], ![1, 2, 3]], by unfold IsSchedule; decide, by decide⟩

/-- With the chain `0 → 1`, job `1` starts after job `0` leaves the last machine and is late. -/
private theorem chained_late : ¬ F3UnitChainsLateJobsFeasible ([3, 4], [(0, 1)], 0) := by
  rintro ⟨S, hS, hc⟩
  have h0 := hS.1 ⟨0, by decide⟩
  have h1 := hS.1 ⟨1, by decide⟩
  have h01 := hS.2.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hl := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 hc))
    (Finset.mem_univ ⟨1, by decide⟩)
  simp at h0 h1 h01 hl
  omega

/-- The decision problem rejects the well-formed chained instance. -/
example : WellFormed (([3, 4], [(0, 1)], 0) : F3UnitChainsLateJobsInstance) ∧
    f3UnitChainsLateJobsDec (bitEncode (([3, 4], [(0, 1)], 0) : F3UnitChainsLateJobsInstance)) =
      false :=
  ⟨chains_arc, by simp [f3UnitChainsLateJobsDec, bitDecode_bitEncode, chained_late]⟩

/-- A job with two immediate successors is malformed, although it has an on-time schedule. -/
example : F3UnitChainsLateJobsFeasible ([9, 9, 9], [(0, 1), (0, 2)], 0) ∧
    ¬ WellFormed (([9, 9, 9], [(0, 1), (0, 2)], 0) : F3UnitChainsLateJobsInstance) := by
  refine ⟨⟨![![0, 1, 2], ![3, 4, 5], ![4, 5, 6]], by unfold IsSchedule; decide, by decide⟩, ?_⟩
  rintro ⟨-, -, h, -⟩
  exact absurd (h (0, 1) (by simp) (0, 2) (by simp) rfl) (by decide)

/-- An arc naming a missing job is malformed, although the schedule never reads it. -/
example : F3UnitChainsLateJobsFeasible ([3], [(0, 5)], 0) ∧
    ¬ WellFormed (([3], [(0, 5)], 0) : F3UnitChainsLateJobsInstance) := by
  refine ⟨⟨![![0, 1, 2]], by unfold IsSchedule; decide, by decide⟩, ?_⟩
  rintro ⟨-, h, -⟩
  exact absurd (h (0, 5) (by simp)).2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : f3UnitChainsLateJobsDec [true] = false := by
  have h : bitDecode (α := F3UnitChainsLateJobsInstance) [true] = none := rfl
  simp [f3UnitChainsLateJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs
