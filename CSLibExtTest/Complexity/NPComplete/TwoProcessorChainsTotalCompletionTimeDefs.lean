/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTimeDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTime

open TwoProcessorTreePrecedenceCompletionTime
  (TwoProcessorTreePrecedenceCompletionTimeInstance IsInTree IsOutTree
    TwoProcessorTreePrecedenceCompletionTimeFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TwoProcessorTreePrecedenceCompletionTimeInstance) :
    twoProcessorChainsTotalCompletionTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorTreePrecedenceCompletionTimeFeasible i := by
  simp [twoProcessorChainsTotalCompletionTimeDec, bitDecode_bitEncode]

open TwoProcessorTreePrecedenceCompletionTime (Task Prec ImmediatePredecessor toParent)
open SchedulingToMinimizeWeightedCompletionTime (running taskLength weightedCompletionTime)

/-- Short name for the instance type. -/
private abbrev Inst : Type := TwoProcessorTreePrecedenceCompletionTimeInstance

/-- If every task ends by `H`, at most two run at each time before `H`, the precedence pairs are
respected and the bound holds, the schedule is feasible. -/
private theorem feasible_of (i : Inst) (σ : Task i → ℕ) (H : ℕ)
    (hH : ∀ t, σ t + taskLength (toParent i) t ≤ H)
    (hsmall : ∀ u < H, (running (toParent i) σ u).card ≤ i.1)
    (hprec : ∀ t t', Prec i t t' → σ t + taskLength (toParent i) t ≤ σ t')
    (hK : weightedCompletionTime (toParent i) σ ≤ i.2.2.1) :
    TwoProcessorTreePrecedenceCompletionTimeFeasible i := by
  refine ⟨σ, fun u => ?_, hprec, hK⟩
  by_cases hu : u < H
  · exact hsmall u hu
  · have : running (toParent i) σ u = ∅ :=
      Finset.filter_eq_empty_iff.2 fun t _ h => by have := hH t; omega
    simp [this]

/-- Two unit tasks of weight `1`, task `0` before task `1`, two processors, bound `3`. -/
private abbrev yes : Inst := (2, [(1, 1), (1, 1)], 3, [(0, 1)])

/-- The same with bound `2`. -/
private abbrev no : Inst := (2, [(1, 1), (1, 1)], 2, [(0, 1)])

/-- The single pair is a strict order. -/
private theorem yes_strict : IsStrictOrder (Task yes) (Prec yes) :=
  { irrefl := by unfold Prec; decide, trans := by unfold Prec; decide }

/-- Task `0` at time `0`, task `1` at time `1`: weighted completion `1 + 2 = 3`. -/
private theorem yes_feasible : TwoProcessorTreePrecedenceCompletionTimeFeasible yes :=
  feasible_of _ (fun t => t) 2 (by decide) (by decide) (by unfold Prec; decide) (by decide)

/-- Task `1` starts after task `0` ends, at `1` or later, so the completion times add up to at
least `1 + 2 = 3`. -/
private theorem no_infeasible : ¬ TwoProcessorTreePrecedenceCompletionTimeFeasible no := by
  rintro ⟨σ, -, hprec, hK⟩
  have h := hprec 0 1 (by unfold Prec; decide)
  have e : ∀ t, taskLength (toParent no) t = 1 ∧
      SchedulingToMinimizeWeightedCompletionTime.weight (toParent no) t = 1 := by decide
  change ∑ t : Fin 2, (σ t + taskLength (toParent no) t) *
    SchedulingToMinimizeWeightedCompletionTime.weight (toParent no) t ≤ 2 at hK
  simp only [Fin.sum_univ_two, (e 0).1, (e 0).2, (e 1).1, (e 1).2] at hK
  rw [(e 0).1] at h
  omega

/-- The decision problem accepts `yes`. -/
example : twoProcessorChainsTotalCompletionTimeDec (bitEncode yes) = true := by
  have hw : WellFormed yes :=
    ⟨⟨by unfold SchedulingToMinimizeWeightedCompletionTime.WellFormed; decide, rfl, by decide,
      by decide, yes_strict, Or.inl (by unfold IsInTree ImmediatePredecessor Prec; decide)⟩,
    by unfold IsInTree ImmediatePredecessor Prec; decide,
    by unfold IsOutTree ImmediatePredecessor Prec; decide, by decide⟩
  simp [twoProcessorChainsTotalCompletionTimeDec, bitDecode_bitEncode, hw, yes_feasible]

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ twoProcessorChainsTotalCompletionTimeDec (bitEncode no) = false := by
  refine ⟨?_, ?_⟩
  · exact ⟨⟨by unfold SchedulingToMinimizeWeightedCompletionTime.WellFormed; decide, rfl, by decide,
      by decide, yes_strict, Or.inl (by unfold IsInTree ImmediatePredecessor Prec; decide)⟩,
    by unfold IsInTree ImmediatePredecessor Prec; decide,
    by unfold IsOutTree ImmediatePredecessor Prec; decide, by decide⟩
  · simp [twoProcessorChainsTotalCompletionTimeDec, bitDecode_bitEncode, no_infeasible]

/-- Three unit tasks in the out-tree `0 < 1`, `0 < 2`, weight `1`, bound `5`. -/
private abbrev tree : Inst := (2, [(1, 1), (1, 1), (1, 1)], 5, [(0, 1), (0, 2)])

/-- The out-tree is well formed for the tree-precedence problem and feasible (`0` at time `0`,
`1`, `2` at time `1`: `1 + 2 + 2 = 5`), but task `0` has two immediate successors, so the order is
not a set of chains: rejected. -/
example : TwoProcessorTreePrecedenceCompletionTime.WellFormed tree ∧
    TwoProcessorTreePrecedenceCompletionTimeFeasible tree ∧ ¬ WellFormed tree := by
  refine ⟨⟨by unfold SchedulingToMinimizeWeightedCompletionTime.WellFormed; decide, rfl,
    by decide, by decide,
    { irrefl := by unfold Prec; decide, trans := by unfold Prec; decide },
    Or.inr (by unfold IsOutTree ImmediatePredecessor Prec; decide)⟩,
    feasible_of _ (fun t => if (t : ℕ) = 0 then 0 else 1) 2 (by decide) (by decide)
      (by unfold Prec; decide) (by decide), ?_⟩
  rintro ⟨-, h, -, -⟩
  exact absurd (h 0 1 2 (by unfold ImmediatePredecessor Prec; decide)
    (by unfold ImmediatePredecessor Prec; decide)) (by decide)

/-- Equal weights `2` satisfy the tree-precedence problem, but this restriction asks for weight
`1`. -/
example : ¬ WellFormed ((2, [(1, 2), (1, 2)], 6, [(0, 1)]) : Inst) :=
  fun h => absurd h.2.2.2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorChainsTotalCompletionTimeDec [true] = false := by
  have h : bitDecode (α := TwoProcessorTreePrecedenceCompletionTimeInstance) [true] = none := rfl
  simp [twoProcessorChainsTotalCompletionTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTime
