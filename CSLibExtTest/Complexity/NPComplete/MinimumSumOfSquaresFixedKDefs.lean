/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumSumOfSquaresFixedKDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSumOfSquaresFixedK

open MetaMathlibExt.Complexity.NPComplete.MinimumSumOfSquares (MinimumSumOfSquaresFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- For every `K`, the decision problem accepts an encoding exactly when the instance is well
formed for `K` and feasible. -/
example (K : ℕ) (i : MinimumSumOfSquaresFixedKInstance) :
    minimumSumOfSquaresFixedKDec K (bitEncode i) = true ↔
      WellFormed K i ∧ MinimumSumOfSquaresFixedKFeasible K i := by
  simp [minimumSumOfSquaresFixedKDec, bitDecode_bitEncode]

/-- Two elements of size `1` and the bound `J`. -/
private abbrev pair (J : ℕ) : MinimumSumOfSquaresFixedKInstance := ([1, 1], J)

/-- With `K = 2`, splitting the pair gives `2`. -/
private theorem pair_two_feasible : MinimumSumOfSquaresFixedKFeasible 2 (pair 2) := by
  unfold MinimumSumOfSquaresFixedKFeasible MinimumSumOfSquaresFeasible
    MinimumSumOfSquares.sumOfSquares withK
  decide

/-- With `K = 2`, every partition costs `2` or `4`. -/
private theorem pair_one_infeasible : ¬ MinimumSumOfSquaresFixedKFeasible 2 (pair 1) := by
  unfold MinimumSumOfSquaresFixedKFeasible MinimumSumOfSquaresFeasible
    MinimumSumOfSquares.sumOfSquares withK
  decide

/-- The decision problem for `K = 2` accepts the encoding of `pair 2`. -/
example : minimumSumOfSquaresFixedKDec 2 (bitEncode (pair 2)) = true := by
  have hw : WellFormed 2 (pair 2) := by
    unfold WellFormed MinimumSumOfSquares.WellFormed withK; decide
  simp [minimumSumOfSquaresFixedKDec, bitDecode_bitEncode, hw, pair_two_feasible]

/-- It rejects the encoding of the well-formed instance `pair 1`. -/
example : WellFormed 2 (pair 1) ∧ minimumSumOfSquaresFixedKDec 2 (bitEncode (pair 1)) = false := by
  refine ⟨by unfold WellFormed MinimumSumOfSquares.WellFormed withK; decide, ?_⟩
  simp [minimumSumOfSquaresFixedKDec, bitDecode_bitEncode, pair_one_infeasible]

/-- The restriction fixes `K`: MINIMUM SUM OF SQUARES accepts `([1, 1], 2, 2)` with two parts,
but with `K = 1` the same sizes and bound are rejected, `(1 + 1)² = 4 > 2`. -/
example : MinimumSumOfSquares.minimumSumOfSquaresDec (bitEncode (([1, 1], 2, 2) :
      MinimumSumOfSquares.MinimumSumOfSquaresInstance)) = true ∧
    minimumSumOfSquaresFixedKDec 1 (bitEncode (pair 2)) = false := by
  have hw : MinimumSumOfSquares.WellFormed ([1, 1], 2, 2) := by
    unfold MinimumSumOfSquares.WellFormed; decide
  have hf : MinimumSumOfSquaresFeasible ([1, 1], 2, 2) := by
    unfold MinimumSumOfSquaresFeasible MinimumSumOfSquares.sumOfSquares; decide
  have h1 : ¬ MinimumSumOfSquaresFixedKFeasible 1 (pair 2) := by
    unfold MinimumSumOfSquaresFixedKFeasible MinimumSumOfSquaresFeasible
      MinimumSumOfSquares.sumOfSquares withK
    decide
  exact ⟨by simp [MinimumSumOfSquares.minimumSumOfSquaresDec, bitDecode_bitEncode, hw, hf],
    by simp [minimumSumOfSquaresFixedKDec, bitDecode_bitEncode, h1]⟩

/-- Malformed: `K = 3` parts for two elements. The feasibility predicate alone accepts the
instance. -/
example : MinimumSumOfSquaresFixedKFeasible 3 (pair 2) ∧ ¬ WellFormed 3 (pair 2) ∧
    minimumSumOfSquaresFixedKDec 3 (bitEncode (pair 2)) = false := by
  have hw : ¬ WellFormed 3 (pair 2) := by
    unfold WellFormed MinimumSumOfSquares.WellFormed withK; decide
  refine ⟨by
    unfold MinimumSumOfSquaresFixedKFeasible MinimumSumOfSquaresFeasible
      MinimumSumOfSquares.sumOfSquares withK
    decide, hw, ?_⟩
  simp [minimumSumOfSquaresFixedKDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example (K : ℕ) : minimumSumOfSquaresFixedKDec K [true] = false := by
  have h : bitDecode (α := MinimumSumOfSquaresFixedKInstance) [true] = none := rfl
  simp [minimumSumOfSquaresFixedKDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumSumOfSquaresFixedK
