/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumDistanceBinaryLinearCodeDefs
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.MinimumDistanceBinaryLinearCode

open Matrix
open MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes
  (DecodingOfLinearCodesInstance coeffMatrix)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MinimumDistanceBinaryLinearCodeInstance) :
    minimumDistanceBinaryLinearCodeDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumDistanceBinaryLinearCodeFeasible i := by
  simp [minimumDistanceBinaryLinearCodeDec, bitDecode_bitEncode]

/-- Two rows `(1)` and `(1)`, the all-zero `y = (0)`, and the bound `K`. -/
private abbrev twoOnes (K : ℕ) : MinimumDistanceBinaryLinearCodeInstance :=
  ([[true], [true]], [false], K)

/-- `x = (1, 1)` has weight `2` and `x A = 1 + 1 = 0`. -/
private theorem twoOnes_two_feasible : MinimumDistanceBinaryLinearCodeFeasible (twoOnes 2) := by
  refine ⟨![1, 1], by decide, by decide, ?_⟩
  ext c
  fin_cases c
  simp [vecMul, dotProduct, coeffMatrix, Fin.sum_univ_two]
  decide

/-- Each nonzero `x` of weight `1` gives `x A = 1`. -/
private theorem twoOnes_one_infeasible :
    ¬ MinimumDistanceBinaryLinearCodeFeasible (twoOnes 1) := by
  unfold MinimumDistanceBinaryLinearCodeFeasible
  decide

/-- The decision problem accepts the encoding of `twoOnes 2`. -/
example : minimumDistanceBinaryLinearCodeDec (bitEncode (twoOnes 2)) = true := by
  have hw : WellFormed (twoOnes 2) := by unfold WellFormed DecodingOfLinearCodes.WellFormed; decide
  simp [minimumDistanceBinaryLinearCodeDec, bitDecode_bitEncode, hw, twoOnes_two_feasible]

/-- It rejects the encoding of the well-formed instance `twoOnes 1`. -/
example : WellFormed (twoOnes 1) ∧
    minimumDistanceBinaryLinearCodeDec (bitEncode (twoOnes 1)) = false := by
  refine ⟨by unfold WellFormed DecodingOfLinearCodes.WellFormed; decide, ?_⟩
  simp [minimumDistanceBinaryLinearCodeDec, bitDecode_bitEncode, twoOnes_one_infeasible]

/-- The restriction: `y = (1)` is not zero. The feasibility predicate ignores `y` and accepts the
instance, and so does DECODING OF LINEAR CODES (`x = (1, 0)` gives `y`); this problem rejects
it. -/
example : MinimumDistanceBinaryLinearCodeFeasible (([[true], [true]], [true], 2) :
      MinimumDistanceBinaryLinearCodeInstance) ∧
    DecodingOfLinearCodes.DecodingOfLinearCodesFeasible ([[true], [true]], [true], 2) ∧
    ¬ WellFormed (([[true], [true]], [true], 2) : MinimumDistanceBinaryLinearCodeInstance) := by
  refine ⟨twoOnes_two_feasible, ⟨![1, 0], by decide, ?_⟩, ?_⟩
  · ext c
    fin_cases c
    simp [vecMul, dotProduct, coeffMatrix, DecodingOfLinearCodes.target, Fin.sum_univ_two]
  · unfold WellFormed DecodingOfLinearCodes.WellFormed; decide

/-- The zero vector is excluded: it has weight `0` and `0 A = 0`. -/
example : ¬ MinimumDistanceBinaryLinearCodeFeasible (([[true]], [false], 1) :
    MinimumDistanceBinaryLinearCodeInstance) := by
  unfold MinimumDistanceBinaryLinearCodeFeasible
  decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumDistanceBinaryLinearCodeDec [true] = false := by
  have h : bitDecode (α := MinimumDistanceBinaryLinearCodeInstance) [true] = none := rfl
  simp [minimumDistanceBinaryLinearCodeDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumDistanceBinaryLinearCode
