/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletionDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletion

open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance Prec running taskLength)
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletion
  (PrecedenceConstrainedSchedulingTotalCompletionFeasible)
open MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespan (WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two unit jobs, batch capacity `b`, the pairs `ps`, and the total-completion bound `K`. -/
private abbrev twoJobs (b : ℕ) (ps : List (ℕ × ℕ)) (K : ℕ) :
    PrecedenceConstrainedSchedulingInstance :=
  ([1, 1], b, ps, K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : PrecedenceConstrainedSchedulingInstance) :
    unitPrecedenceParallelBatchingTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecedenceConstrainedSchedulingTotalCompletionFeasible i := by
  simp [unitPrecedenceParallelBatchingTotalCompletionDec, bitDecode_bitEncode]

/-- The chain `0 → 1` with capacity `1` is well formed. -/
private theorem chain_wellFormed (K : ℕ) (hK : K = 3 ∨ K = 2) :
    WellFormed (twoJobs 1 [(0, 1)] K) := by
  rcases hK with rfl | rfl <;>
  · refine ⟨⟨by decide, by decide, by decide, { irrefl := ?_, trans := ?_ }, by decide⟩,
      by decide⟩
    · unfold Prec; decide
    · unfold Prec; decide

/-- Job `t` at time `t`: completions `1 + 2 = 3`. -/
private theorem chain_three_feasible :
    PrecedenceConstrainedSchedulingTotalCompletionFeasible (twoJobs 1 [(0, 1)] 3) := by
  refine ⟨fun t => t.1, fun u => ?_, by unfold Prec; decide, by decide⟩
  by_cases hu : u < 2
  · interval_cases u <;> decide
  · unfold running
    rw [Finset.filter_false_of_mem fun t _ => by
      have ht : t.1 < 2 := t.2
      have hl : taskLength (twoJobs 1 [(0, 1)] 3) t = 1 := by fin_cases t <;> rfl
      rw [hl]; dsimp only; omega]
    simp

/-- The chain puts job `1` at `1` or later, so the total completion is at least `3`. -/
private theorem chain_two_infeasible :
    ¬ PrecedenceConstrainedSchedulingTotalCompletionFeasible (twoJobs 1 [(0, 1)] 2) := by
  rintro ⟨σ, -, hprec, hsum⟩
  have h := hprec 0 1 (by unfold Prec; decide)
  change σ 0 + 1 ≤ σ 1 at h
  change ∑ t : Fin 2, (σ t + taskLength (twoJobs 1 [(0, 1)] 2) t) ≤ 2 at hsum
  rw [Fin.sum_univ_two] at hsum
  change σ 0 + 1 + (σ 1 + 1) ≤ 2 at hsum
  omega

/-- The decision problem accepts the encoding of the chain with bound `3`. -/
example :
    unitPrecedenceParallelBatchingTotalCompletionDec (bitEncode (twoJobs 1 [(0, 1)] 3)) =
      true := by
  simp [unitPrecedenceParallelBatchingTotalCompletionDec, bitDecode_bitEncode,
    chain_wellFormed 3 (.inl rfl), chain_three_feasible]

/-- It rejects the encoding of the well-formed chain with bound `2`. -/
example : WellFormed (twoJobs 1 [(0, 1)] 2) ∧
    unitPrecedenceParallelBatchingTotalCompletionDec (bitEncode (twoJobs 1 [(0, 1)] 2)) =
      false :=
  ⟨chain_wellFormed 2 (.inr rfl), by
    simp [unitPrecedenceParallelBatchingTotalCompletionDec, bitDecode_bitEncode,
      chain_two_infeasible]⟩

/-- Malformed but feasible: capacity `2` is not below the two jobs, which then share one batch
with total completion `2`; the decision problem rejects the instance only through
`WellFormed`. -/
example : PrecedenceConstrainedSchedulingTotalCompletionFeasible (twoJobs 2 [] 2) ∧
    unitPrecedenceParallelBatchingTotalCompletionDec (bitEncode (twoJobs 2 [] 2)) = false := by
  have hw : ¬ WellFormed (twoJobs 2 [] 2) := fun h => absurd h.2 (by decide)
  refine ⟨⟨fun _ => 0, fun u => (Finset.card_le_univ _).trans (by decide),
    by unfold Prec; decide, by decide⟩, ?_⟩
  simp [unitPrecedenceParallelBatchingTotalCompletionDec, bitDecode_bitEncode, hw]

/-- Malformed: capacity `0`, or the pairs `(0, 1)` and `(1, 0)` (not a strict order). -/
example : ¬ WellFormed (twoJobs 0 [] 3) ∧ ¬ WellFormed (twoJobs 1 [(0, 1), (1, 0)] 3) :=
  ⟨fun h => absurd h.1.2.1 (by decide), fun h =>
    h.1.2.2.2.1.irrefl 0 (h.1.2.2.2.1.trans 0 1 0 (by unfold Prec; decide)
      (by unfold Prec; decide))⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitPrecedenceParallelBatchingTotalCompletionDec [true] = false := by
  have h : bitDecode (α := PrecedenceConstrainedSchedulingInstance) [true] = none := rfl
  simp [unitPrecedenceParallelBatchingTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletion
