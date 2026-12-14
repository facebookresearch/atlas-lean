/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlinesDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlines

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SchedulingWithIndividualDeadlinesInstance) :
    schedulingWithIndividualDeadlinesDec (bitEncode i) = true ↔
      WellFormed i ∧ SchedulingWithIndividualDeadlinesFeasible i := by
  simp [schedulingWithIndividualDeadlinesDec, bitDecode_bitEncode]

/-- `m` processors, tasks `0 < 1`, deadlines `1` and `d`. -/
private abbrev chain (m d : ℕ) : SchedulingWithIndividualDeadlinesInstance := (m, [(0, 1)], [1, d])

/-- `chain 2 2` is well formed: the precedence `0 < 1` is a strict order. -/
private theorem chain_two_wellFormed : WellFormed (chain 2 2) := by
  have h : (∀ a, ¬ Prec (chain 2 2) a a) ∧
      ∀ a b c, Prec (chain 2 2) a b → Prec (chain 2 2) b c → Prec (chain 2 2) a c := by
    unfold Prec; decide
  exact ⟨by decide, by decide, { irrefl := h.1, trans := h.2 }, by decide⟩

/-- `chain 2 1` is well formed. -/
private theorem chain_one_wellFormed : WellFormed (chain 2 1) := by
  have h : (∀ a, ¬ Prec (chain 2 1) a a) ∧
      ∀ a b c, Prec (chain 2 1) a b → Prec (chain 2 1) b c → Prec (chain 2 1) a c := by
    unfold Prec; decide
  exact ⟨by decide, by decide, { irrefl := h.1, trans := h.2 }, by decide⟩

/-- Task `0` at time `0` and task `1` at time `1` meet the deadlines `1` and `2`. -/
private theorem chain_two_feasible : SchedulingWithIndividualDeadlinesFeasible (chain 2 2) :=
  ⟨![0, 1], fun _ => (Finset.card_le_univ _).trans (by simp), by unfold Prec; decide,
    by unfold deadline; decide⟩

/-- With both deadlines `1`, task `1` would have to run at time `0` and after task `0`. -/
private theorem chain_one_infeasible : ¬ SchedulingWithIndividualDeadlinesFeasible (chain 2 1) := by
  rintro ⟨σ, -, hp, hd⟩
  have h01 := hp 0 1 (by unfold Prec; decide)
  have h1 : σ 1 + 1 ≤ 1 := hd 1
  omega

/-- The decision problem accepts the encoding of `chain 2 2`. -/
example : schedulingWithIndividualDeadlinesDec (bitEncode (chain 2 2)) = true := by
  simp [schedulingWithIndividualDeadlinesDec, bitDecode_bitEncode,
    chain_two_wellFormed, chain_two_feasible]

/-- It rejects the encoding of the well-formed instance `chain 2 1`. -/
example : WellFormed (chain 2 1) ∧
    schedulingWithIndividualDeadlinesDec (bitEncode (chain 2 1)) = false :=
  ⟨chain_one_wellFormed, by
    simp [schedulingWithIndividualDeadlinesDec, bitDecode_bitEncode, chain_one_infeasible]⟩

/-- One processor cannot run two independent unit tasks that are both due at time `1`. -/
example : ¬ SchedulingWithIndividualDeadlinesFeasible (1, [], [1, 1]) := by
  rintro ⟨σ, hm, -, hd⟩
  have h0 : σ 0 + 1 ≤ 1 := hd 0
  have h1 : σ 1 + 1 ≤ 1 := hd 1
  have hsub : ({0, 1} : Finset (Task (1, [], [1, 1]))) ⊆ running (1, [], [1, 1]) σ 0 := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [running, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ht with rfl | rfl <;> constructor <;> omega
  have h2 : ({0, 1} : Finset (Task (1, [], [1, 1]))).card = 2 := by decide
  have := (Finset.card_le_card hsub).trans (hm 0)
  omega

/-- Malformed: a pair names task `5`, which does not exist. The precedence relation ignores it,
so the feasibility predicate alone accepts the instance. -/
example : SchedulingWithIndividualDeadlinesFeasible (1, [(0, 5)], [1]) ∧
    ¬ WellFormed ((1, [(0, 5)], [1]) : SchedulingWithIndividualDeadlinesInstance) ∧
    schedulingWithIndividualDeadlinesDec
      (bitEncode ((1, [(0, 5)], [1]) : SchedulingWithIndividualDeadlinesInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 5)], [1]) : SchedulingWithIndividualDeadlinesInstance) := by
    intro h
    exact absurd (h.2.1 (0, 5) (by simp)).2 (by decide)
  refine ⟨⟨fun _ => 0, fun _ => (Finset.card_le_univ _).trans (by simp), by unfold Prec; decide,
    by unfold deadline; decide⟩, hw, ?_⟩
  simp [schedulingWithIndividualDeadlinesDec, bitDecode_bitEncode, hw]

/-- Malformed: no processors (with no tasks, the feasibility predicate holds). -/
example : SchedulingWithIndividualDeadlinesFeasible (0, [], []) ∧
    ¬ WellFormed ((0, [], []) : SchedulingWithIndividualDeadlinesInstance) :=
  ⟨⟨fun _ => 0, fun _ => by simp [running], fun t => t.elim0, fun t => t.elim0⟩,
    fun h => absurd h.1 (by decide)⟩

/-- Two tasks with the pairs `(0, 1)` and `(1, 0)`. -/
private abbrev cyc : SchedulingWithIndividualDeadlinesInstance := (1, [(0, 1), (1, 0)], [2, 2])

/-- Malformed: the cycle `0 < 1 < 0` is not a strict order. -/
example : ¬ WellFormed cyc := by
  rintro ⟨-, -, h, -⟩
  have h01 : Prec cyc 0 1 := by unfold Prec; decide
  have h10 : Prec cyc 1 0 := by unfold Prec; decide
  exact h.irrefl 0 (h.trans _ _ _ h01 h10)

/-- Malformed: a deadline `0`. -/
example : ¬ WellFormed ((1, [], [0]) : SchedulingWithIndividualDeadlinesInstance) := by
  rintro ⟨-, -, -, h⟩
  exact absurd (h 0 (by simp)) (by decide)

/-- Convention: `deadline` reads the deadline list with `getD`. -/
example : deadline (chain 2 3) 1 = 3 := rfl

/-- A lone continuation bit is a truncated instance encoding. -/
example : schedulingWithIndividualDeadlinesDec [true] = false := by
  have h : bitDecode (α := SchedulingWithIndividualDeadlinesInstance) [true] = none := rfl
  simp [schedulingWithIndividualDeadlinesDec, h]

end MetaMathlibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlines
