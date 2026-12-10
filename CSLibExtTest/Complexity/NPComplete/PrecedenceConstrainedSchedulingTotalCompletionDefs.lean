/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletionDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletion

open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance Task taskLength Prec running WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PrecedenceConstrainedSchedulingInstance) :
    precedenceConstrainedSchedulingTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecedenceConstrainedSchedulingTotalCompletionFeasible i := by
  simp [precedenceConstrainedSchedulingTotalCompletionDec, bitDecode_bitEncode]

/-- Arcs that increase the task index and never chain admit no cycle, so they give a strict
order. -/
private theorem strictOrder_of_lt (i : PrecedenceConstrainedSchedulingInstance)
    (h : ∀ a ∈ i.2.2.1, a.1 < a.2) (h2 : ∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.2 ≠ b.1) :
    IsStrictOrder (Task i) (Prec i) where
  irrefl _ ha := absurd (h _ ha) (lt_irrefl _)
  trans _ _ _ hab hbc := absurd rfl (h2 _ hab _ hbc)

/-- At most one of two unit tasks runs at any time when they start at `0` and `1`. -/
private theorem staggered (m : ℕ) (arcs : List (ℕ × ℕ)) (D u : ℕ) :
    (running ([1, 1], m, arcs, D) ![0, 1] u).card ≤ 1 := by
  show (running ([1, 1], 0, [], 0) ![0, 1] u).card ≤ 1
  by_cases hu : u ≤ 1
  · interval_cases u <;> decide
  · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ => ?_)).trans_le
      (Nat.zero_le _)
    fin_cases t <;> simp [taskLength] <;> omega

/-- Two unit tasks both starting at `0` both run at time `0`. -/
private theorem both_run (m : ℕ) (arcs : List (ℕ × ℕ)) (D : ℕ) (σ : Task ([1, 1], m, arcs, D) → ℕ)
    (h0 : σ 0 = 0) (h1 : σ 1 = 0) : (running ([1, 1], m, arcs, D) σ 0).card = 2 := by
  have : running ([1, 1], m, arcs, D) σ 0 = Finset.univ := by
    ext t; fin_cases t <;> simp [running, taskLength, h0, h1]
  rw [this]
  rfl

/-- The chain `0 < 1` on one processor is well formed for every bound `K > 0`. -/
private theorem chain_wf (K : ℕ) (hK : 0 < K) : WellFormed ([1, 1], 1, [(0, 1)], K) :=
  ⟨by simp, Nat.one_pos, by simp, strictOrder_of_lt _ (by simp) (by simp), hK⟩

/-- The chain runs at times `0` and `1` and completes at `1` and `2`, `3` in total: accepted. -/
example : precedenceConstrainedSchedulingTotalCompletionDec (bitEncode (([1, 1], 1, [(0, 1)], 3) :
    PrecedenceConstrainedSchedulingInstance)) = true := by
  have hf : PrecedenceConstrainedSchedulingTotalCompletionFeasible ([1, 1], 1, [(0, 1)], 3) :=
    ⟨![0, 1], staggered _ _ _, by unfold Prec taskLength; decide, by decide⟩
  simp [precedenceConstrainedSchedulingTotalCompletionDec, bitDecode_bitEncode,
    chain_wf 3 (by decide), hf]

/-- Task `1` completes at `2` at the earliest and task `0` at `1`, so the bound `2` fails: the
well-formed instance is rejected. -/
example : WellFormed (([1, 1], 1, [(0, 1)], 2) : PrecedenceConstrainedSchedulingInstance) ∧
    precedenceConstrainedSchedulingTotalCompletionDec (bitEncode (([1, 1], 1, [(0, 1)], 2) :
      PrecedenceConstrainedSchedulingInstance)) = false := by
  have hf : ¬ PrecedenceConstrainedSchedulingTotalCompletionFeasible ([1, 1], 1, [(0, 1)], 2) := by
    rintro ⟨σ, -, hP, hc⟩
    have h := hP 0 1 (by simp [Prec])
    change ∑ t : Fin 2, (σ t + taskLength ([1, 1], 1, [(0, 1)], 2) t) ≤ 2 at hc
    simp [Fin.sum_univ_two, taskLength] at h hc
    omega
  exact ⟨chain_wf 2 (by decide), by
    simp [precedenceConstrainedSchedulingTotalCompletionDec, bitDecode_bitEncode, hf]⟩

/-- The processor count matters: two unrelated unit tasks complete by `1` each, `2` in total,
on two processors, but not on one, where both would run at time `0`. -/
example : PrecedenceConstrainedSchedulingTotalCompletionFeasible ([1, 1], 2, [], 2) ∧
    ¬ PrecedenceConstrainedSchedulingTotalCompletionFeasible ([1, 1], 1, [], 2) := by
  refine ⟨⟨fun _ => 0, fun u => (Finset.card_le_univ _).trans (by simp), by unfold Prec; decide,
    by decide⟩, ?_⟩
  rintro ⟨σ, hcap, -, hc⟩
  change ∑ t : Fin 2, (σ t + taskLength ([1, 1], 1, [], 2) t) ≤ 2 at hc
  simp [Fin.sum_univ_two, taskLength] at hc
  have := hcap 0
  rw [both_run _ _ _ σ (by omega) (by omega)] at this
  simp at this

/-- A task of length `2` is malformed, although it alone completes by `2`. -/
example : PrecedenceConstrainedSchedulingTotalCompletionFeasible ([2], 1, [], 2) ∧
    ¬ WellFormed (([2], 1, [], 2) : PrecedenceConstrainedSchedulingInstance) :=
  ⟨⟨fun _ => 0, fun u => (Finset.card_le_univ _).trans (by simp), by unfold Prec; decide,
    by decide⟩, fun h => absurd (h.1 2 (by simp)) (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : precedenceConstrainedSchedulingTotalCompletionDec [true] = false := by
  have h : bitDecode (α := PrecedenceConstrainedSchedulingInstance) [true] = none := rfl
  simp [precedenceConstrainedSchedulingTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletion
