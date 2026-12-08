/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletionDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletion

open MetaMathlibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTime
  (TwoProcessorTreePrecedenceCompletionTimeInstance
    TwoProcessorTreePrecedenceCompletionTimeFeasible Prec IsInTree IsOutTree
    ImmediatePredecessor toParent)
open SchedulingToMinimizeWeightedCompletionTime (running taskLength weightedCompletionTime)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Batch capacity `b`, two unit jobs of weight `1`, bound `K`, and the chain `0 → 1`. -/
private abbrev chain (b K : ℕ) : TwoProcessorTreePrecedenceCompletionTimeInstance :=
  (b, [(1, 1), (1, 1)], K, [(0, 1)])

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : TwoProcessorTreePrecedenceCompletionTimeInstance) :
    chainsUnitParallelBatchingWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorTreePrecedenceCompletionTimeFeasible i := by
  simp [chainsUnitParallelBatchingWeightedCompletionDec, bitDecode_bitEncode]

/-- The two-processor unit-chains conditions of `chain b K` with the capacity replaced by
`2`. -/
private theorem chain_parent (K : ℕ) (hK : K = 3 ∨ K = 2) :
    TwoProcessorUnitChainsWeightedCompletion.WellFormed (2, (chain 1 K).2) := by
  rcases hK with rfl | rfl <;>
  · refine ⟨rfl, by decide, by decide, { irrefl := ?_, trans := ?_ }, ?_, ?_⟩
    · unfold Prec; decide
    · unfold Prec; decide
    · unfold IsInTree ImmediatePredecessor Prec; decide
    · unfold IsOutTree ImmediatePredecessor Prec; decide

/-- Capacity `1` is a well-formed batch capacity for two jobs. -/
private theorem chain_wellFormed (K : ℕ) (hK : K = 3 ∨ K = 2) : WellFormed (chain 1 K) :=
  ⟨chain_parent K hK, by dsimp only; decide, by dsimp only; decide⟩

/-- Job `t` in its own batch at time `t`: weighted completion `1 + 2 = 3`. -/
private theorem chain_three_feasible :
    TwoProcessorTreePrecedenceCompletionTimeFeasible (chain 1 3) := by
  refine ⟨fun t => t.1, fun u => ?_, by unfold Prec; decide, by decide⟩
  by_cases hu : u < 2
  · interval_cases u <;> decide
  · unfold running
    rw [Finset.filter_false_of_mem fun t _ => by
      have ht : t.1 < 2 := t.2
      have hl : taskLength (toParent (chain 1 3)) t = 1 := by fin_cases t <;> rfl
      rw [hl]; dsimp only; omega]
    simp

/-- The chain makes job `1` complete at `2` or later, so the weighted completion time is at
least `3`. -/
private theorem chain_two_infeasible :
    ¬ TwoProcessorTreePrecedenceCompletionTimeFeasible (chain 1 2) := by
  rintro ⟨σ, -, hprec, hsum⟩
  have h := hprec 0 1 (by unfold Prec; decide)
  change σ 0 + 1 ≤ σ 1 at h
  unfold weightedCompletionTime at hsum
  change ∑ t : Fin 2, (σ t + taskLength (toParent (chain 1 2)) t) *
    SchedulingToMinimizeWeightedCompletionTime.weight (toParent (chain 1 2)) t ≤ 2 at hsum
  rw [Fin.sum_univ_two] at hsum
  change (σ 0 + 1) * 1 + (σ 1 + 1) * 1 ≤ 2 at hsum
  omega

/-- The batch capacity takes the place of the processor count: capacity `1` is well formed here
although the two-processor parent requires exactly `2` processors. -/
example : WellFormed (chain 1 3) ∧
    ¬ TwoProcessorUnitChainsWeightedCompletion.WellFormed (chain 1 3) :=
  ⟨chain_wellFormed 3 (.inl rfl), fun h => absurd h.1 (by decide)⟩

/-- The decision problem accepts the encoding of `chain 1 3`. -/
example : chainsUnitParallelBatchingWeightedCompletionDec (bitEncode (chain 1 3)) = true := by
  simp [chainsUnitParallelBatchingWeightedCompletionDec, bitDecode_bitEncode,
    chain_wellFormed 3 (.inl rfl), chain_three_feasible]

/-- It rejects the encoding of the well-formed instance `chain 1 2`. -/
example : WellFormed (chain 1 2) ∧
    chainsUnitParallelBatchingWeightedCompletionDec (bitEncode (chain 1 2)) = false :=
  ⟨chain_wellFormed 2 (.inr rfl), by
    simp [chainsUnitParallelBatchingWeightedCompletionDec, bitDecode_bitEncode,
      chain_two_infeasible]⟩

/-- Malformed but feasible: capacity `2` is not below the number of jobs; the schedule above
still meets the bound, and the decision problem rejects the instance only through
`WellFormed`. -/
example : TwoProcessorTreePrecedenceCompletionTimeFeasible (chain 2 3) ∧
    chainsUnitParallelBatchingWeightedCompletionDec (bitEncode (chain 2 3)) = false := by
  have hw : ¬ WellFormed (chain 2 3) := fun h => absurd h.2.2 (by decide)
  obtain ⟨σ, hcap, hprec, hsum⟩ := chain_three_feasible
  refine ⟨⟨σ, fun u => (hcap u).trans (by decide), hprec, hsum⟩, ?_⟩
  simp [chainsUnitParallelBatchingWeightedCompletionDec, bitDecode_bitEncode, hw]

/-- Malformed: capacity `0`, or a job of length `2`. -/
example : ¬ WellFormed (chain 0 3) ∧
    ¬ WellFormed ((1, [(2, 1), (1, 1)], 3, [(0, 1)]) :
      TwoProcessorTreePrecedenceCompletionTimeInstance) :=
  ⟨fun h => absurd h.2.1 (by decide), fun h => absurd (h.1.2.1 (2, 1) (by decide)) (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : chainsUnitParallelBatchingWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := TwoProcessorTreePrecedenceCompletionTimeInstance) [true] = none := rfl
  simp [chainsUnitParallelBatchingWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletion
