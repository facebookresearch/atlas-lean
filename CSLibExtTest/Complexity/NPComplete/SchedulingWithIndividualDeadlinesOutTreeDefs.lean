/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlinesOutTreeDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlinesOutTree

open SchedulingWithIndividualDeadlines
  (SchedulingWithIndividualDeadlinesInstance SchedulingWithIndividualDeadlinesFeasible Prec Task
    deadline)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is a well-formed
out-tree instance and feasible. -/
example (i : SchedulingWithIndividualDeadlinesInstance) :
    schedulingWithIndividualDeadlinesOutTreeDec (bitEncode i) = true ↔
      WellFormed i ∧ SchedulingWithIndividualDeadlinesFeasible i := by
  simp [schedulingWithIndividualDeadlinesOutTreeDec, bitDecode_bitEncode]

/-- Two processors, the out-tree `0 < 1`, `0 < 2`, deadlines `1`, `d`, `d`. -/
private abbrev fork (d : ℕ) : SchedulingWithIndividualDeadlinesInstance :=
  (2, [(0, 1), (0, 2)], [1, d, d])

/-- Three processors, the in-tree `0 < 2`, `1 < 2`, deadlines `1`, `1`, `2`. -/
private abbrev join : SchedulingWithIndividualDeadlinesInstance := (3, [(0, 2), (1, 2)], [1, 1, 2])

/-- `fork 2` is well formed: a strict order in which every task has at most one immediate
predecessor. -/
private theorem fork_two_wellFormed : WellFormed (fork 2) := by
  have h : (∀ a, ¬ Prec (fork 2) a a) ∧
      ∀ a b c, Prec (fork 2) a b → Prec (fork 2) b c → Prec (fork 2) a c := by
    unfold Prec; decide
  refine ⟨⟨by decide, by decide, { irrefl := h.1, trans := h.2 }, by decide⟩, ?_⟩
  unfold ImmediatePredecessor Prec; decide

/-- `fork 1` is well formed. -/
private theorem fork_one_wellFormed : WellFormed (fork 1) := by
  have h : (∀ a, ¬ Prec (fork 1) a a) ∧
      ∀ a b c, Prec (fork 1) a b → Prec (fork 1) b c → Prec (fork 1) a c := by
    unfold Prec; decide
  refine ⟨⟨by decide, by decide, { irrefl := h.1, trans := h.2 }, by decide⟩, ?_⟩
  unfold ImmediatePredecessor Prec; decide

/-- Task `0` at time `0`, then tasks `1` and `2` together at time `1` on the two processors. -/
private theorem fork_two_feasible : SchedulingWithIndividualDeadlinesFeasible (fork 2) := by
  refine ⟨![0, 1, 1], fun u => ?_, by unfold Prec; decide, by unfold deadline; decide⟩
  by_cases hu : u = 1
  · subst hu; decide
  · refine (Finset.card_le_card (t := {0}) fun t ht => ?_).trans (by decide)
    simp only [SchedulingWithIndividualDeadlines.running, Finset.mem_filter, Finset.mem_univ,
      true_and] at ht
    simp only [Finset.mem_singleton]
    revert ht
    fin_cases t <;> simp <;> omega

/-- With deadline `1`, task `1` would have to run at time `0` and after task `0`. -/
private theorem fork_one_infeasible : ¬ SchedulingWithIndividualDeadlinesFeasible (fork 1) := by
  rintro ⟨σ, -, hp, hd⟩
  have h01 := hp 0 1 (by unfold Prec; decide)
  have h1 : σ 1 + 1 ≤ 1 := hd 1
  omega

/-- The decision problem accepts the encoding of `fork 2`. -/
example : schedulingWithIndividualDeadlinesOutTreeDec (bitEncode (fork 2)) = true := by
  simp [schedulingWithIndividualDeadlinesOutTreeDec, bitDecode_bitEncode, fork_two_wellFormed,
    fork_two_feasible]

/-- It rejects the encoding of the well-formed instance `fork 1`. -/
example : WellFormed (fork 1) ∧
    schedulingWithIndividualDeadlinesOutTreeDec (bitEncode (fork 1)) = false :=
  ⟨fork_one_wellFormed, by
    simp [schedulingWithIndividualDeadlinesOutTreeDec, bitDecode_bitEncode, fork_one_infeasible]⟩

/-- Malformed: the in-tree `join`, where task `2` has the two immediate predecessors `0` and `1`.
It is a well-formed instance of the general problem and feasible, so only the out-tree condition
rejects it. -/
example : SchedulingWithIndividualDeadlines.WellFormed join ∧
    SchedulingWithIndividualDeadlinesFeasible join ∧ ¬ WellFormed join ∧
    schedulingWithIndividualDeadlinesOutTreeDec (bitEncode join) = false := by
  have h : (∀ a, ¬ Prec join a a) ∧ ∀ a b c, Prec join a b → Prec join b c → Prec join a c := by
    unfold Prec; decide
  have hw : ¬ WellFormed join := by
    rintro ⟨-, h⟩
    have h02 : ImmediatePredecessor join 0 2 := by unfold ImmediatePredecessor Prec; decide
    have h12 : ImmediatePredecessor join 1 2 := by unfold ImmediatePredecessor Prec; decide
    exact absurd (h 2 0 1 h02 h12) (by decide)
  refine ⟨⟨by decide, by decide, { irrefl := h.1, trans := h.2 }, by decide⟩,
    ⟨![0, 0, 1], fun _ => (Finset.card_le_univ _).trans (by simp), by unfold Prec; decide,
      by unfold deadline; decide⟩, hw, ?_⟩
  simp [schedulingWithIndividualDeadlinesOutTreeDec, bitDecode_bitEncode, hw]

/-- The chain `0 < 1 < 2` with its transitive pair `(0, 2)` listed. -/
private abbrev chain3 : SchedulingWithIndividualDeadlinesInstance :=
  (1, [(0, 1), (1, 2), (0, 2)], [1, 2, 3])

/-- Only immediate predecessors count: in `chain3`, task `0` precedes task `2` without being its
immediate predecessor. -/
example : Prec chain3 0 2 ∧ ¬ ImmediatePredecessor chain3 0 2 := by
  unfold ImmediatePredecessor Prec; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : schedulingWithIndividualDeadlinesOutTreeDec [true] = false := by
  have h : bitDecode (α := SchedulingWithIndividualDeadlinesInstance) [true] = none := rfl
  simp [schedulingWithIndividualDeadlinesOutTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlinesOutTree
