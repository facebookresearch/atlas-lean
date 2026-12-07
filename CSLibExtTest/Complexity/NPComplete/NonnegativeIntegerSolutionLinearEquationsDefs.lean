/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquationsDefs

namespace MetaMathlibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquations

open IntegerProgramming (toInt dot)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : NonnegativeIntegerSolutionLinearEquationsInstance) :
    nonnegativeIntegerSolutionLinearEquationsDec (bitEncode i) = true ↔
      WellFormed i ∧ NonnegativeIntegerSolutionLinearEquationsFeasible i := by
  simp [nonnegativeIntegerSolutionLinearEquationsDec, bitDecode_bitEncode]

/-- One variable and the single equation `a y = b`. -/
private abbrev oneEq (a : ℕ × ℕ) (b : ℕ × ℕ) : NonnegativeIntegerSolutionLinearEquationsInstance :=
  (1, [([a], b)])

/-- `y = 2` solves `2 y = 4`. -/
private theorem four_feasible :
    NonnegativeIntegerSolutionLinearEquationsFeasible (oneEq (2, 0) (4, 0)) :=
  ⟨[2], rfl, fun p hp => by
    rw [List.mem_singleton.mp hp]
    simp [dot, toInt]⟩

/-- `2 y = 3` has no integer solution. -/
private theorem three_infeasible :
    ¬ NonnegativeIntegerSolutionLinearEquationsFeasible (oneEq (2, 0) (3, 0)) := by
  rintro ⟨y, hl, h⟩
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
  have := h _ (List.mem_singleton_self _)
  simp [dot, toInt] at this
  omega

/-- `y = -1` is not a non-negative solution. -/
private theorem neg_infeasible :
    ¬ NonnegativeIntegerSolutionLinearEquationsFeasible (oneEq (1, 0) (0, 1)) := by
  rintro ⟨y, hl, h⟩
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
  have := h _ (List.mem_singleton_self _)
  simp [dot, toInt] at this

/-- The decision problem accepts the encoding of `2 y = 4`. -/
example : nonnegativeIntegerSolutionLinearEquationsDec
    (bitEncode (oneEq (2, 0) (4, 0))) = true := by
  have hw : WellFormed (oneEq (2, 0) (4, 0)) := by unfold WellFormed; decide
  simp [nonnegativeIntegerSolutionLinearEquationsDec, bitDecode_bitEncode, hw, four_feasible]

/-- It rejects the encoding of the well-formed instance `2 y = 3`. -/
example : WellFormed (oneEq (2, 0) (3, 0)) ∧
    nonnegativeIntegerSolutionLinearEquationsDec (bitEncode (oneEq (2, 0) (3, 0))) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [nonnegativeIntegerSolutionLinearEquationsDec, bitDecode_bitEncode, three_infeasible]

/-- It rejects `y = -1`, solvable over the integers but not over the non-negative ones. -/
example : WellFormed (oneEq (1, 0) (0, 1)) ∧
    nonnegativeIntegerSolutionLinearEquationsDec (bitEncode (oneEq (1, 0) (0, 1))) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [nonnegativeIntegerSolutionLinearEquationsDec, bitDecode_bitEncode, neg_infeasible]

/-- Malformed: a tuple of length `2` with `m = 1`. `dot` truncates to the shorter tuple, so the
feasibility predicate alone accepts the instance. -/
example : NonnegativeIntegerSolutionLinearEquationsFeasible (1, [([(1, 0), (5, 0)], (1, 0))]) ∧
    ¬ WellFormed ((1, [([(1, 0), (5, 0)], (1, 0))]) :
      NonnegativeIntegerSolutionLinearEquationsInstance) ∧
    nonnegativeIntegerSolutionLinearEquationsDec (bitEncode ((1, [([(1, 0), (5, 0)], (1, 0))]) :
      NonnegativeIntegerSolutionLinearEquationsInstance)) = false := by
  have hw : ¬ WellFormed ((1, [([(1, 0), (5, 0)], (1, 0))]) :
      NonnegativeIntegerSolutionLinearEquationsInstance) := by unfold WellFormed; decide
  refine ⟨⟨[1], rfl, fun p hp => ?_⟩, hw, ?_⟩
  · rw [List.mem_singleton.mp hp]
    simp [dot, toInt]
  · simp [nonnegativeIntegerSolutionLinearEquationsDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : nonnegativeIntegerSolutionLinearEquationsDec [true] = false := by
  have h : bitDecode (α := NonnegativeIntegerSolutionLinearEquationsInstance) [true] = none := rfl
  simp [nonnegativeIntegerSolutionLinearEquationsDec, h]

end MetaMathlibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquations
