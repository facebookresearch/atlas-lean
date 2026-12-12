/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorScheduling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MultiprocessorSchedulingInstance) :
    multiprocessorSchedulingDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiprocessorSchedulingFeasible i := by
  simp [multiprocessorSchedulingDec, bitDecode_bitEncode]

/-- Two unit tasks, one processor, deadline `D`. -/
private abbrev two (D : ℕ) : MultiprocessorSchedulingInstance := ([1, 1], 1, D)

/-- Membership in `running`. -/
private theorem mem_running (i : MultiprocessorSchedulingInstance) (σ : Task i → ℕ) (u : ℕ)
    (t : Task i) : t ∈ running i σ u ↔ σ t ≤ u ∧ u < σ t + taskLength i t := by
  simp [running]

/-- With unit tasks started at their indices, at most one task runs at any time. -/
private theorem staggered_card (u : ℕ) :
    (running (two 2) (fun t => (t : ℕ)) u).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  rw [mem_running] at ha hb
  have la : taskLength (two 2) a = 1 := by fin_cases a <;> rfl
  have lb : taskLength (two 2) b = 1 := by fin_cases b <;> rfl
  rw [la] at ha
  rw [lb] at hb
  exact Fin.ext (by omega)

/-- Running the tasks one after the other meets the deadline `2`. -/
private theorem two_feasible : MultiprocessorSchedulingFeasible (two 2) :=
  ⟨fun t => t, staggered_card, fun t => by fin_cases t <;> decide⟩

/-- With deadline `1` both tasks start at `0` and two tasks run on one processor. -/
private theorem two_infeasible : ¬ MultiprocessorSchedulingFeasible (two 1) := by
  rintro ⟨σ, hm, hD⟩
  have h0 : σ ⟨0, by decide⟩ = 0 := by have := hD ⟨0, by decide⟩; change σ _ + 1 ≤ 1 at this; omega
  have h1 : σ ⟨1, by decide⟩ = 0 := by have := hD ⟨1, by decide⟩; change σ _ + 1 ≤ 1 at this; omega
  have hr : running (two 1) σ 0 = Finset.univ := by
    ext t
    simp only [Finset.mem_univ, iff_true]
    rw [mem_running]
    fin_cases t
    · exact ⟨h0.le, by rw [h0]; decide⟩
    · exact ⟨h1.le, by rw [h1]; decide⟩
  have := hm 0
  rw [hr] at this
  exact absurd this (by decide)

/-- The decision problem accepts the encoding of `two 2`. -/
example : multiprocessorSchedulingDec (bitEncode (two 2)) = true := by
  have hw : WellFormed (two 2) := by unfold WellFormed; decide
  simp [multiprocessorSchedulingDec, bitDecode_bitEncode, hw, two_feasible]

/-- It rejects the encoding of the well-formed instance `two 1`. -/
example : WellFormed (two 1) ∧ multiprocessorSchedulingDec (bitEncode (two 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [multiprocessorSchedulingDec, bitDecode_bitEncode, two_infeasible]

/-- Malformed: a task of length `0`, which no processor time is needed for, so the instance is
feasible. -/
example : MultiprocessorSchedulingFeasible (([0], 1, 1) : MultiprocessorSchedulingInstance) ∧
    ¬ WellFormed (([0], 1, 1) : MultiprocessorSchedulingInstance) := by
  refine ⟨⟨fun _ => 0, fun u => ?_, fun t => by fin_cases t; decide⟩, by unfold WellFormed; decide⟩
  refine (Finset.card_eq_zero.mpr ?_).trans_le (Nat.zero_le _)
  ext t
  simp [running, taskLength]

/-- Malformed: no processors, or the deadline `0`. -/
example : ¬ WellFormed (([1], 0, 1) : MultiprocessorSchedulingInstance) ∧
    ¬ WellFormed (([1], 1, 0) : MultiprocessorSchedulingInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiprocessorSchedulingDec [true] = false := by
  have h : bitDecode (α := MultiprocessorSchedulingInstance) [true] = none := rfl
  simp [multiprocessorSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorScheduling
