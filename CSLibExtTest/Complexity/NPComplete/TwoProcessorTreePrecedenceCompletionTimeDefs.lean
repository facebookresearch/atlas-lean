/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTimeDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTime

open SchedulingToMinimizeWeightedCompletionTime
  (SchedulingToMinimizeWeightedCompletionTimeInstance running taskLength weightedCompletionTime)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TwoProcessorTreePrecedenceCompletionTimeInstance) :
    twoProcessorTreePrecedenceCompletionTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorTreePrecedenceCompletionTimeFeasible i := by
  simp [twoProcessorTreePrecedenceCompletionTimeDec, bitDecode_bitEncode]

open TwoProcessorTreePrecedenceCompletionTime (Task)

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
example : twoProcessorTreePrecedenceCompletionTimeDec (bitEncode yes) = true := by
  have hw : WellFormed yes :=
    ⟨by unfold SchedulingToMinimizeWeightedCompletionTime.WellFormed; decide, rfl, by decide,
    by decide, yes_strict, Or.inl (by unfold IsInTree ImmediatePredecessor Prec; decide)⟩
  simp [twoProcessorTreePrecedenceCompletionTimeDec, bitDecode_bitEncode, hw, yes_feasible]

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ twoProcessorTreePrecedenceCompletionTimeDec (bitEncode no) = false := by
  refine ⟨?_, ?_⟩
  · exact ⟨by unfold SchedulingToMinimizeWeightedCompletionTime.WellFormed; decide, rfl, by decide,
    by decide, yes_strict, Or.inl (by unfold IsInTree ImmediatePredecessor Prec; decide)⟩
  · simp [twoProcessorTreePrecedenceCompletionTimeDec, bitDecode_bitEncode, no_infeasible]

/-- Unequal weights `1` and `2` are malformed, although both tasks at time `0` meet the bound
`1 + 2 = 3`. -/
example : TwoProcessorTreePrecedenceCompletionTimeFeasible ((2, [(1, 1), (1, 2)], 3, []) : Inst) ∧
    ¬ WellFormed ((2, [(1, 1), (1, 2)], 3, []) : Inst) :=
  ⟨feasible_of _ (fun _ => 0) 1 (by decide) (by decide) (by unfold Prec; decide) (by decide),
    fun h => absurd h.2.2.1 (by decide)⟩

/-- Four unit tasks with each of `0`, `1` below each of `2`, `3`, bound `6`. -/
private abbrev grid : Inst :=
  (2, [(1, 1), (1, 1), (1, 1), (1, 1)], 6, [(0, 2), (0, 3), (1, 2), (1, 3)])

/-- Task `0` has two immediate successors and task `2` two immediate predecessors, so the order
is neither an in-tree nor an out-tree: the instance is feasible (`0`, `1` at time `0`, `2`, `3`
at time `1`) but malformed. -/
example : TwoProcessorTreePrecedenceCompletionTimeFeasible grid ∧ ¬ WellFormed grid := by
  refine ⟨feasible_of _ (fun t => if (t : ℕ) < 2 then 0 else 1) 2 (by decide) (by decide)
    (by unfold Prec; decide) (by decide), ?_⟩
  rintro ⟨-, -, -, -, -, h | h⟩
  · exact absurd (h 0 2 3 (by unfold ImmediatePredecessor Prec; decide)
      (by unfold ImmediatePredecessor Prec; decide)) (by decide)
  · exact absurd (h 2 0 1 (by unfold ImmediatePredecessor Prec; decide)
      (by unfold ImmediatePredecessor Prec; decide)) (by decide)

/-- Three processors are not two. -/
example : ¬ WellFormed ((3, [(1, 1)], 1, []) : Inst) := fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorTreePrecedenceCompletionTimeDec [true] = false := by
  have h : bitDecode (α := TwoProcessorTreePrecedenceCompletionTimeInstance) [true] = none := rfl
  simp [twoProcessorTreePrecedenceCompletionTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTime
