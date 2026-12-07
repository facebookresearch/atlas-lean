/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDeadlineThreeDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDeadlineThree

open PrecedenceConstrainedScheduling (PrecedenceConstrainedSchedulingInstance
  PrecedenceConstrainedSchedulingFeasible Task taskLength Prec running)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PrecedenceConstrainedSchedulingInstance) :
    precedenceConstrainedSchedulingDeadlineThreeDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i := by
  simp [precedenceConstrainedSchedulingDeadlineThreeDec, bitDecode_bitEncode]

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

/-- The chain `0 < 1` of unit tasks on `m > 0` processors is well formed for every `D > 0`. -/
private theorem chain_wf (m D : ℕ) (hm : 0 < m) (hD : 0 < D) :
    PrecedenceConstrainedScheduling.WellFormed ([1, 1], m, [(0, 1)], D) :=
  ⟨by simp, hm, by simp, strictOrder_of_lt _ (by simp) (by simp), hD⟩

/-- The chain runs at times `0` and `1` on one processor and ends by `2`. -/
private theorem chain_two (D : ℕ) (hD : 2 ≤ D) :
    PrecedenceConstrainedSchedulingFeasible ([1, 1], 1, [(0, 1)], D) :=
  ⟨![0, 1], staggered _ _ _, fun t => by fin_cases t <;> simp [taskLength] <;> omega,
    fun t t' h => by fin_cases t <;> fin_cases t' <;> simp_all [Prec, taskLength]⟩

/-- With deadline `1` both tasks start at `0`, so task `1` does not follow task `0`. -/
private theorem chain_one : ¬ PrecedenceConstrainedSchedulingFeasible ([1, 1], 1, [(0, 1)], 1) := by
  rintro ⟨σ, -, hD, hP⟩
  have h := hP 0 1 (by simp [Prec])
  have e := hD 1
  simp [taskLength] at h e
  omega

/-- The chain on one processor with deadline `3` is accepted. -/
example : precedenceConstrainedSchedulingDeadlineThreeDec (bitEncode (([1, 1], 1, [(0, 1)], 3) :
    PrecedenceConstrainedSchedulingInstance)) = true := by
  have hw : WellFormed (([1, 1], 1, [(0, 1)], 3) : PrecedenceConstrainedSchedulingInstance) :=
    ⟨chain_wf 1 3 Nat.one_pos (by decide), rfl⟩
  simp [precedenceConstrainedSchedulingDeadlineThreeDec, bitDecode_bitEncode, hw,
    chain_two 3 (by decide)]

/-- The chain `0 < 1 < 2 < 3` of unit tasks, all six pairs listed. -/
private abbrev four : PrecedenceConstrainedSchedulingInstance :=
  ([1, 1, 1, 1], 1, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 3)

/-- The six pairs of `four` form a strict order. -/
private theorem four_strictOrder : IsStrictOrder (Task four) (Prec four) where
  irrefl a ha := by fin_cases a <;> simp [Prec] at ha
  trans a b c hab hbc := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [Prec]

/-- Four chained unit tasks need four time units, so the deadline `3` fails: the well-formed
instance is rejected. -/
example : WellFormed four ∧ precedenceConstrainedSchedulingDeadlineThreeDec (bitEncode four) =
    false := by
  have hf : ¬ PrecedenceConstrainedSchedulingFeasible four := by
    rintro ⟨σ, -, hD, hP⟩
    have h01 := hP 0 1 (by simp [Prec])
    have h12 := hP 1 2 (by simp [Prec])
    have h23 := hP 2 3 (by simp [Prec])
    have e := hD 3
    simp [taskLength] at h01 h12 h23 e
    omega
  exact ⟨⟨⟨by simp, Nat.one_pos, by simp, four_strictOrder, by decide⟩, rfl⟩,
    by simp [precedenceConstrainedSchedulingDeadlineThreeDec, bitDecode_bitEncode, hf]⟩

/-- The deadline must be `3`: with deadline `4` the chain is a well-formed and feasible instance
of the general problem, but malformed here. -/
example : PrecedenceConstrainedScheduling.WellFormed ([1, 1], 1, [(0, 1)], 4) ∧
    PrecedenceConstrainedSchedulingFeasible ([1, 1], 1, [(0, 1)], 4) ∧
    ¬ WellFormed (([1, 1], 1, [(0, 1)], 4) : PrecedenceConstrainedSchedulingInstance) :=
  ⟨chain_wf 1 4 Nat.one_pos (by decide), chain_two 4 (by decide), fun h => absurd h.2 (by decide)⟩

/-- A task of length `2` is malformed, although it alone ends by `3`. -/
example : PrecedenceConstrainedSchedulingFeasible ([2], 1, [], 3) ∧
    ¬ WellFormed (([2], 1, [], 3) : PrecedenceConstrainedSchedulingInstance) :=
  ⟨⟨fun _ => 0, fun u => (Finset.card_le_univ _).trans (by simp), by unfold taskLength; decide,
    by unfold Prec; decide⟩, fun h => absurd (h.1.1 2 (by simp)) (by decide)⟩

/-- With deadline `1` the chain is well formed for the general problem but infeasible. -/
example : ¬ PrecedenceConstrainedSchedulingFeasible ([1, 1], 1, [(0, 1)], 1) := chain_one

/-- A lone continuation bit is a truncated instance encoding. -/
example : precedenceConstrainedSchedulingDeadlineThreeDec [true] = false := by
  have h : bitDecode (α := PrecedenceConstrainedSchedulingInstance) [true] = none := rfl
  simp [precedenceConstrainedSchedulingDeadlineThreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDeadlineThree
