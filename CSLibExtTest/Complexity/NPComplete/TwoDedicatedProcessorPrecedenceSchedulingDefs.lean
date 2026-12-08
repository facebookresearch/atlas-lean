/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceSchedulingDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceScheduling

open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance Task taskLength Prec running)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DedicatedProcessorsInstance) :
    twoDedicatedProcessorPrecedenceSchedulingDec (bitEncode i) = true ↔
      WellFormed i ∧ DedicatedProcessorsFeasible i := by
  simp [twoDedicatedProcessorPrecedenceSchedulingDec, bitDecode_bitEncode]

/-- Arcs that increase the task index and never chain admit no cycle, so they give a strict
order. -/
private theorem strictOrder_of_lt (i : PrecedenceConstrainedSchedulingInstance)
    (h : ∀ a ∈ i.2.2.1, a.1 < a.2) (h2 : ∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.2 ≠ b.1) :
    IsStrictOrder (Task i) (Prec i) where
  irrefl _ ha := absurd (h _ ha) (lt_irrefl _)
  trans _ _ _ hab hbc := absurd rfl (h2 _ hab _ hbc)

/-- Two unrelated unit tasks on two processors with deadline `1`, task `t` on processor
`procs[t]`. -/
private abbrev pair (procs : List ℕ) : DedicatedProcessorsInstance := (([1, 1], 2, [], 1), procs)

/-- The pair is well formed whenever its two processors are `0` or `1`. -/
private theorem pair_wf (p q : ℕ) (hp : p < 2) (hq : q < 2) : WellFormed (pair [p, q]) :=
  ⟨⟨⟨by simp, Nat.two_pos, by simp, strictOrder_of_lt _ (by simp) (by simp), Nat.one_pos⟩, rfl,
    by simp [hp, hq]⟩, rfl⟩

/-- Both tasks run at time `0`, on processors `0` and `1`: accepted. -/
example : twoDedicatedProcessorPrecedenceSchedulingDec (bitEncode (pair [0, 1])) = true := by
  have hf : DedicatedProcessorsFeasible (pair [0, 1]) :=
    ⟨fun _ => 0, fun u => (Finset.card_le_univ _).trans (by simp), by unfold taskLength; decide,
      by unfold Prec; decide, by unfold processor taskLength; decide⟩
  simp [twoDedicatedProcessorPrecedenceSchedulingDec, bitDecode_bitEncode,
    pair_wf 0 1 (by decide) (by decide), hf]

/-- With deadline `1` both tasks start at `0`, but tasks on the same processor `0` must run in
disjoint intervals: the well-formed pair is rejected, although two processors would suffice
without the dedication. -/
example : PrecedenceConstrainedScheduling.PrecedenceConstrainedSchedulingFeasible (pair [0, 0]).1 ∧
    WellFormed (pair [0, 0]) ∧
    twoDedicatedProcessorPrecedenceSchedulingDec (bitEncode (pair [0, 0])) = false := by
  have hf : ¬ DedicatedProcessorsFeasible (pair [0, 0]) := by
    rintro ⟨σ, -, hD, -, hp⟩
    have e0 := hD 0
    have e1 := hD 1
    have d := hp 0 1 (by decide) rfl
    simp [taskLength] at e0 e1 d
    omega
  exact ⟨⟨fun _ => 0, fun u => (Finset.card_le_univ _).trans (by simp),
    by unfold taskLength; decide, by unfold Prec; decide⟩, pair_wf 0 0 (by decide) (by decide),
    by simp [twoDedicatedProcessorPrecedenceSchedulingDec, bitDecode_bitEncode, hf]⟩

/-- A missing processor reads as `0`. -/
example : processor (pair [1]) 1 = 0 := rfl

/-- Processor `2` is out of range for `m = 2`: malformed, although the dedicated schedule is
feasible. -/
example : DedicatedProcessorsFeasible (pair [0, 2]) ∧ ¬ WellFormed (pair [0, 2]) :=
  ⟨⟨fun _ => 0, fun u => (Finset.card_le_univ _).trans (by simp), by unfold taskLength; decide,
      by unfold Prec; decide, by unfold processor taskLength; decide⟩,
    fun h => absurd (h.1.2.2 2 (by simp)) (by decide)⟩

/-- Three processors satisfy the general dedicated well-formedness but not `m = 2`. -/
example : DedicatedWellFormed ((([1], 3, [], 1), [0]) : DedicatedProcessorsInstance) ∧
    ¬ WellFormed ((([1], 3, [], 1), [0]) : DedicatedProcessorsInstance) :=
  ⟨⟨⟨by simp, by decide, by simp, strictOrder_of_lt _ (by simp) (by simp), by decide⟩, rfl,
    by simp⟩, fun h => absurd h.2 (by decide)⟩

/-- One listed processor for two tasks is malformed. -/
example : ¬ WellFormed (pair [0]) := fun h => absurd h.1.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoDedicatedProcessorPrecedenceSchedulingDec [true] = false := by
  have h : bitDecode (α := DedicatedProcessorsInstance) [true] = none := rfl
  simp [twoDedicatedProcessorPrecedenceSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceScheduling
