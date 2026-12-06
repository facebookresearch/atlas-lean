/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardinessDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardiness

open MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitTaskTardiness
  (PrecedenceUnitTaskTardinessInstance Prec)
open MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness
  (Task taskLength weight deadline)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Three unit tasks of weight `1` with due dates `d₀, d₁, d₂`, the chain `0 → 1 → 2` (with its
implied pair `0 → 2`), bound `K`, and batch capacity `b`. -/
private abbrev chain (d₀ d₁ d₂ K b : ℕ) : ChainsUnitParallelBatchingTotalTardinessInstance :=
  ((([(1, 1, d₀), (1, 1, d₁), (1, 1, d₂)], K), [(0, 1), (1, 2), (0, 2)]), b)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : ChainsUnitParallelBatchingTotalTardinessInstance) :
    chainsUnitParallelBatchingTotalTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ ChainsUnitParallelBatchingTotalTardinessFeasible i := by
  simp [chainsUnitParallelBatchingTotalTardinessDec, bitDecode_bitEncode]

/-- The two chain instances used below, with capacity `1`, are well formed. -/
private theorem chain_wellFormed (i : ChainsUnitParallelBatchingTotalTardinessInstance)
    (hi : i = chain 1 2 3 1 1 ∨ i = chain 1 1 1 2 1) : WellFormed i := by
  rcases hi with rfl | rfl <;>
  · refine ⟨⟨⟨by unfold SequencingToMinimizeWeightedTardiness.WellFormed; decide, by decide,
      by decide, { irrefl := ?_, trans := ?_ }⟩, ?_, ?_⟩, by decide, by decide⟩
    · unfold Prec; decide
    · unfold Prec; decide
    · unfold ChainsUnitTaskTardiness.ImmediatePredecessor Prec; decide
    · unfold ChainsUnitTaskTardiness.ImmediatePredecessor Prec; decide

/-- One task per batch, at times `0`, `1`, `2`: no task is late. -/
private theorem chain_feasible :
    ChainsUnitParallelBatchingTotalTardinessFeasible (chain 1 2 3 1 1) := by
  refine ⟨fun t => t.1, fun u => ?_, by unfold Prec; decide, by decide⟩
  by_cases hu : u < 3
  · interval_cases u <;> decide
  · rw [Finset.filter_false_of_mem fun t _ => by
      have ht : t.1 < 3 := t.2; dsimp only; omega]
    simp

/-- With all due dates `1`, task `1` starts at `1` or later and task `2` at `2` or later, so the
total tardiness is at least `1 + 2 = 3`. -/
private theorem chain_infeasible :
    ¬ ChainsUnitParallelBatchingTotalTardinessFeasible (chain 1 1 1 2 1) := by
  rintro ⟨σ, -, hprec, hsum⟩
  have h01 := hprec 0 1 (by unfold Prec; decide)
  have h12 := hprec 1 2 (by unfold Prec; decide)
  change σ 0 + 1 ≤ σ 1 at h01
  change σ 1 + 1 ≤ σ 2 at h12
  have hsub : ({1, 2} : Finset (Task (chain 1 1 1 2 1).1.1)) ⊆ Finset.univ.filter fun t =>
      deadline (chain 1 1 1 2 1).1.1 t < σ t + taskLength (chain 1 1 1 2 1).1.1 t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ht with rfl | rfl
    · change 1 < σ 1 + 1; omega
    · change 1 < σ 2 + 1; omega
  have := Finset.sum_le_sum_of_subset (f := fun t =>
    (σ t + taskLength (chain 1 1 1 2 1).1.1 t - deadline (chain 1 1 1 2 1).1.1 t) *
      weight (chain 1 1 1 2 1).1.1 t) hsub
  rw [Finset.sum_pair (by decide)] at this
  change (σ 1 + 1 - 1) * 1 + (σ 2 + 1 - 1) * 1 ≤ _ at this
  change _ ≤ 2 at hsum
  omega

/-- Capacity `2` lets two unrelated unit tasks share a batch at time `0`. -/
example : ChainsUnitParallelBatchingTotalTardinessFeasible
    (((([(1, 1, 1), (1, 1, 1), (1, 1, 1)], 1), []), 2)) := by
  refine ⟨fun t => if t.1 = 2 then 1 else 0, fun u => ?_, by unfold Prec; decide, by decide⟩
  by_cases hu : u < 2
  · interval_cases u <;> decide
  · rw [Finset.filter_false_of_mem fun t _ => by dsimp only; split <;> omega]
    simp

/-- The decision problem accepts the encoding of the chain with due dates `1, 2, 3`. -/
example : chainsUnitParallelBatchingTotalTardinessDec (bitEncode (chain 1 2 3 1 1)) = true := by
  simp [chainsUnitParallelBatchingTotalTardinessDec, bitDecode_bitEncode,
    chain_wellFormed _ (.inl rfl), chain_feasible]

/-- It rejects the encoding of the well-formed chain with all due dates `1` and bound `2`. -/
example : WellFormed (chain 1 1 1 2 1) ∧
    chainsUnitParallelBatchingTotalTardinessDec (bitEncode (chain 1 1 1 2 1)) = false :=
  ⟨chain_wellFormed _ (.inr rfl), by
    simp [chainsUnitParallelBatchingTotalTardinessDec, bitDecode_bitEncode, chain_infeasible]⟩

/-- Malformed but feasible: capacity `3` is not below the number of tasks; the schedule above
still works, and the decision problem rejects the instance only through `WellFormed`. -/
example : ChainsUnitParallelBatchingTotalTardinessFeasible (chain 1 2 3 1 3) ∧
    chainsUnitParallelBatchingTotalTardinessDec (bitEncode (chain 1 2 3 1 3)) = false := by
  have hw : ¬ WellFormed (chain 1 2 3 1 3) := fun h => absurd h.2.2 (by decide)
  obtain ⟨σ, hcap, hprec, hsum⟩ := chain_feasible
  refine ⟨⟨σ, fun u => (hcap u).trans (by decide), hprec, hsum⟩, ?_⟩
  simp [chainsUnitParallelBatchingTotalTardinessDec, bitDecode_bitEncode, hw]

/-- Malformed: capacity `0`. -/
example : ¬ WellFormed (chain 1 2 3 1 0) := fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : chainsUnitParallelBatchingTotalTardinessDec [true] = false := by
  have h : bitDecode (α := ChainsUnitParallelBatchingTotalTardinessInstance) [true] = none := rfl
  simp [chainsUnitParallelBatchingTotalTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardiness
