/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCostsDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCosts

open MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimes
  (SequencingWithDeadlinesAndSetUpTimesInstance Task taskLength deadline compiler
    IsOneProcessorSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SequencingWithDeadlinesAndChangeoverCostsInstance) :
    sequencingWithDeadlinesAndChangeoverCostsDec (bitEncode i) = true ↔
      WellFormed i ∧ SequencingWithDeadlinesAndChangeoverCostsFeasible i := by
  simp [sequencingWithDeadlinesAndChangeoverCostsDec, bitDecode_bitEncode]

/-- `totalChangeoverCost` with its condition decided on the finitely many tasks. -/
private theorem total_eq (i : SequencingWithDeadlinesAndChangeoverCostsInstance)
    (σ : Task i.1 → ℕ) : totalChangeoverCost i σ =
      ∑ t', if ∃ t, σ t < σ t' ∧ (∀ t'', ¬ (σ t < σ t'' ∧ σ t'' < σ t')) ∧
        compiler i.1 t ≠ compiler i.1 t' then changeoverCost i (compiler i.1 t') else 0 := by
  unfold totalChangeoverCost ChangeoverBefore
  congr 1
  funext t'
  congr 1

/-- Compilers of changeover costs `5` and `3`, two unit tasks due at `2` with compilers `0` and
`1`, and the bound `K`. -/
private abbrev two (K : ℕ) : SequencingWithDeadlinesAndChangeoverCostsInstance :=
  (([5, 3], [(1, 2, 0), (1, 2, 1)]), K)

/-- Task `0` then task `1`: one changeover, to compiler `1`, of cost `3`. -/
private theorem two_three_feasible : SequencingWithDeadlinesAndChangeoverCostsFeasible (two 3) :=
  ⟨![0, 1], by unfold IsOneProcessorSchedule taskLength; decide,
    by unfold taskLength deadline; decide,
    by rw [total_eq]; unfold changeoverCost compiler; decide⟩

/-- Either order makes a changeover, of cost `3` or `5`, above the bound `2`. -/
private theorem two_two_infeasible :
    ¬ SequencingWithDeadlinesAndChangeoverCostsFeasible (two 2) := by
  rintro ⟨σ, ⟨hi, -⟩, hd, hc⟩
  have h0 : σ 0 + 1 ≤ 2 := hd 0
  have h1 : σ 1 + 1 ≤ 2 := hd 1
  have hne : σ 0 ≠ σ 1 := fun h => absurd (hi h) (by decide)
  have hσ : σ = ![0, 1] ∨ σ = ![1, 0] := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · left; funext t; fin_cases t <;> simp <;> omega
    · right; funext t; fin_cases t <;> simp <;> omega
  rw [total_eq] at hc
  revert hc
  unfold changeoverCost compiler
  rcases hσ with rfl | rfl <;> decide

/-- The decision problem accepts the encoding of `two 3`. -/
example : sequencingWithDeadlinesAndChangeoverCostsDec (bitEncode (two 3)) = true := by
  have hw : WellFormed (two 3) := by
    unfold WellFormed SequencingWithDeadlinesAndSetUpTimes.WellFormed; decide
  simp [sequencingWithDeadlinesAndChangeoverCostsDec, bitDecode_bitEncode, hw, two_three_feasible]

/-- It rejects the encoding of the well-formed instance `two 2`. -/
example : WellFormed (two 2) ∧
    sequencingWithDeadlinesAndChangeoverCostsDec (bitEncode (two 2)) = false := by
  refine ⟨by unfold WellFormed SequencingWithDeadlinesAndSetUpTimes.WellFormed; decide, ?_⟩
  simp [sequencingWithDeadlinesAndChangeoverCostsDec, bitDecode_bitEncode, two_two_infeasible]

/-- The first task has no direct predecessor, so a lone task costs nothing. -/
example : SequencingWithDeadlinesAndChangeoverCostsFeasible (([5], [(1, 1, 0)]), 0) :=
  ⟨fun _ => 0, by unfold IsOneProcessorSchedule taskLength; decide,
    by unfold taskLength deadline; decide,
    by rw [total_eq]; unfold changeoverCost compiler; decide⟩

/-- An idle gap does not hide a changeover: with task `1` at time `3` its direct predecessor is
still task `0`. -/
example : totalChangeoverCost (two 0) ![0, 3] = 3 := by
  rw [total_eq]; unfold changeoverCost compiler; decide

/-- Malformed: task `1` names compiler `2`, outside the two listed compilers. Its changeover
cost reads as `0` (`getD`), so the feasibility predicate alone accepts the bound `0`. -/
example : SequencingWithDeadlinesAndChangeoverCostsFeasible (([5, 3], [(1, 2, 0), (1, 2, 2)]), 0) ∧
    ¬ WellFormed (([5, 3], [(1, 2, 0), (1, 2, 2)]), 0) := by
  refine ⟨⟨![0, 1], by unfold IsOneProcessorSchedule taskLength; decide,
    by unfold taskLength deadline; decide,
    by rw [total_eq]; unfold changeoverCost compiler; decide⟩, ?_⟩
  unfold WellFormed SequencingWithDeadlinesAndSetUpTimes.WellFormed; decide

/-- Malformed: a task of length `0`. -/
example : ¬ WellFormed (([5], [(0, 1, 0)]), 0) := by
  unfold WellFormed SequencingWithDeadlinesAndSetUpTimes.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : sequencingWithDeadlinesAndChangeoverCostsDec [true] = false := by
  have h : bitDecode (α := SequencingWithDeadlinesAndChangeoverCostsInstance) [true] = none := rfl
  simp [sequencingWithDeadlinesAndChangeoverCostsDec, h]

end MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCosts
