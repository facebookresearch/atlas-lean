/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessorsDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessors

open ResourceConstrainedScheduling (Task req bound running)
open ResourceConstrainedSchedulingPrecedenceZeroOrBound
  (PrecedenceResourceSchedulingInstance PrecedenceWellFormed PrecedenceFeasible Prec)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Three processors as one resource of bound `3`, two unrelated unit tasks of degrees of
concurrency `a` and `b`, and deadline `D`. -/
private abbrev twoTasks (a b D : ℕ) : PrecedenceResourceSchedulingInstance :=
  ((3, 1, [3], [[a], [b]], D), [])

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : PrecedenceResourceSchedulingInstance) :
    concurrentTaskSchedulingThreeProcessorsDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecedenceFeasible i := by
  simp [concurrentTaskSchedulingThreeProcessorsDec, bitDecode_bitEncode]

/-- A missing requirement or bound reads as `0` (`List.getD`). -/
example :
    req ((3, 1, [3], [[]], 1) :
      ResourceConstrainedScheduling.ResourceConstrainedSchedulingInstance) ⟨0, by decide⟩ 0 = 0 ∧
    bound ((3, 1, [3], [[2]], 1) :
      ResourceConstrainedScheduling.ResourceConstrainedSchedulingInstance) 1 = 0 := ⟨rfl, rfl⟩

/-- The instances with degrees `(2, 1)` and `(2, 2)` are well formed. -/
private theorem twoTasks_wellFormed (b D : ℕ) (h : (b, D) = (1, 1) ∨ (b, D) = (2, 1)) :
    WellFormed (twoTasks 2 b D) := by
  rcases h with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
  · refine ⟨⟨by unfold ResourceConstrainedScheduling.WellFormed; decide, by decide,
      { irrefl := ?_, trans := ?_ }⟩, rfl, rfl, rfl, by unfold req; decide⟩
    · unfold Prec; decide
    · unfold Prec; decide

/-- Degrees `2` and `1` fit the three processors together at time `0`. -/
private theorem twoTasks_feasible : PrecedenceFeasible (twoTasks 2 1 1) := by
  have hrun : ∀ u, 0 < u → running (twoTasks 2 1 1).1 (fun _ => 0) u = ∅ := fun u hu =>
    Finset.filter_false_of_mem fun t _ => by dsimp only; omega
  refine ⟨fun _ => 0, by decide, fun u => ?_, by unfold Prec; decide, fun u k hk => ?_⟩
  · rcases Nat.eq_zero_or_pos u with rfl | hu
    · decide
    · rw [hrun u hu]; simp
  · have hk0 : k = 0 := by change k < 1 at hk; omega
    subst hk0
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · decide
    · rw [hrun u hu]; simp

/-- With deadline `1` both tasks run at time `0`, needing `2 + 2 = 4` of the three
processors. -/
private theorem twoTasks_infeasible : ¬ PrecedenceFeasible (twoTasks 2 2 1) := by
  rintro ⟨σ, hD, -, -, hres⟩
  have hz : ∀ t, σ t = 0 := fun t => by have := hD t; change σ t + 1 ≤ 1 at this; omega
  have h := hres 0 0 (by decide)
  have hrun : running (twoTasks 2 2 1).1 σ 0 = Finset.univ :=
    Finset.filter_true_of_mem fun t _ => by rw [hz t]; omega
  rw [hrun] at h
  exact absurd h (by decide)

/-- With deadline `2` the two tasks of degree `2` run one after the other. -/
example : PrecedenceFeasible (twoTasks 2 2 2) := by
  refine ⟨fun t => t.1, by decide, fun u => ?_, by unfold Prec; decide, fun u k hk => ?_⟩
  · exact (Finset.card_le_univ _).trans (by decide)
  · have hk0 : k = 0 := by change k < 1 at hk; omega
    subst hk0
    by_cases hu : u < 2
    · interval_cases u <;> decide
    · rw [show running (twoTasks 2 2 2).1 (fun t => t.1) u = ∅ from
        Finset.filter_false_of_mem fun t _ => by
          have ht : t.1 < 2 := t.2; dsimp only; omega]
      simp

/-- The decision problem accepts the encoding of the tasks of degrees `2` and `1`. -/
example : concurrentTaskSchedulingThreeProcessorsDec (bitEncode (twoTasks 2 1 1)) = true := by
  simp [concurrentTaskSchedulingThreeProcessorsDec, bitDecode_bitEncode,
    twoTasks_wellFormed 1 1 (.inl rfl), twoTasks_feasible]

/-- It rejects the encoding of the well-formed instance with two tasks of degree `2` and
deadline `1`. -/
example : WellFormed (twoTasks 2 2 1) ∧
    concurrentTaskSchedulingThreeProcessorsDec (bitEncode (twoTasks 2 2 1)) = false :=
  ⟨twoTasks_wellFormed 2 1 (.inr rfl), by
    simp [concurrentTaskSchedulingThreeProcessorsDec, bitDecode_bitEncode, twoTasks_infeasible]⟩

/-- Malformed but feasible: a task of degree `3` alone uses all three processors at time `0`;
the parent model accepts it, and the decision problem rejects it only through `WellFormed`. -/
example : PrecedenceFeasible ((3, 1, [3], [[3]], 1), []) ∧
    ¬ WellFormed (((3, 1, [3], [[3]], 1), []) : PrecedenceResourceSchedulingInstance) := by
  refine ⟨⟨fun _ => 0, by decide, fun u => (Finset.card_le_univ _).trans (by decide),
    by unfold Prec; decide, fun u k hk => ?_⟩, fun h => ?_⟩
  · have hk0 : k = 0 := by change k < 1 at hk; omega
    subst hk0
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (by decide)
  · rcases h.2.2.2.2 ⟨0, by decide⟩ with h | h <;> exact absurd h (by decide)

/-- Malformed: two processors, or a resource bound other than `3`. -/
example :
    ¬ WellFormed (((2, 1, [3], [[1]], 1), []) : PrecedenceResourceSchedulingInstance) ∧
    ¬ WellFormed (((3, 1, [2], [[1]], 1), []) : PrecedenceResourceSchedulingInstance) :=
  ⟨fun h => absurd h.2.1 (by decide), fun h => absurd h.2.2.2.1 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : concurrentTaskSchedulingThreeProcessorsDec [true] = false := by
  have h : bitDecode (α := PrecedenceResourceSchedulingInstance) [true] = none := rfl
  simp [concurrentTaskSchedulingThreeProcessorsDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessors
