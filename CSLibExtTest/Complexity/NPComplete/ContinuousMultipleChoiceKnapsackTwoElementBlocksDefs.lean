/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackTwoElementBlocksDefs
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackTwoElementBlocks

open ContinuousMultipleChoiceKnapsack (ContinuousMultipleChoiceKnapsackInstance
  ContinuousMultipleChoiceKnapsackFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : ContinuousMultipleChoiceKnapsackInstance) :
    continuousMultipleChoiceKnapsackTwoElementBlocksDec (bitEncode i) = true ↔
      WellFormed i ∧ ContinuousMultipleChoiceKnapsackFeasible i := by
  simp [continuousMultipleChoiceKnapsackTwoElementBlocksDec, bitDecode_bitEncode]

/-- Taking the item of size `1` and value `1` whole fills size `1` with value `1`. -/
private theorem pair_feasible :
    ContinuousMultipleChoiceKnapsackFeasible (([[(1, 1), (2, 2)]], 1, 1) :
      ContinuousMultipleChoiceKnapsackInstance) :=
  ⟨[(1, 1)], by simp, [1], rfl, by norm_num, by norm_num, by norm_num⟩

/-- The decision problem accepts a two-element block. -/
example : continuousMultipleChoiceKnapsackTwoElementBlocksDec (bitEncode (([[(1, 1), (2, 2)]],
    1, 1) : ContinuousMultipleChoiceKnapsackInstance)) = true := by
  have hw : WellFormed (([[(1, 1), (2, 2)]], 1, 1) : ContinuousMultipleChoiceKnapsackInstance) := by
    unfold WellFormed ContinuousMultipleChoiceKnapsack.WellFormed; decide
  simp [continuousMultipleChoiceKnapsackTwoElementBlocksDec, bitDecode_bitEncode, hw,
    pair_feasible]

/-- Either item of the block reaches value at most `1 / 2` within size `1`. -/
private theorem low_infeasible :
    ¬ ContinuousMultipleChoiceKnapsackFeasible (([[(2, 1), (3, 1)]], 1, 1) :
      ContinuousMultipleChoiceKnapsackInstance) := by
  rintro ⟨choice, hch, r, hr, -, hsize, hval⟩
  rcases hch with _ | ⟨hu, hnil⟩
  cases hnil
  match r, hr with
  | [q], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> simp at hsize hval <;> linarith

/-- The decision problem rejects the well-formed low-value block. -/
example : WellFormed (([[(2, 1), (3, 1)]], 1, 1) : ContinuousMultipleChoiceKnapsackInstance) ∧
    continuousMultipleChoiceKnapsackTwoElementBlocksDec (bitEncode (([[(2, 1), (3, 1)]], 1, 1) :
      ContinuousMultipleChoiceKnapsackInstance)) = false := by
  refine ⟨by unfold WellFormed ContinuousMultipleChoiceKnapsack.WellFormed; decide, ?_⟩
  simp [continuousMultipleChoiceKnapsackTwoElementBlocksDec, bitDecode_bitEncode, low_infeasible]

/-- A three-element block is a well-formed feasible instance of the parent problem. -/
private theorem triple_parent :
    ContinuousMultipleChoiceKnapsack.WellFormed (([[(1, 1), (1, 1), (1, 1)]], 1, 1) :
      ContinuousMultipleChoiceKnapsackInstance) ∧
    ContinuousMultipleChoiceKnapsackFeasible (([[(1, 1), (1, 1), (1, 1)]], 1, 1) :
      ContinuousMultipleChoiceKnapsackInstance) :=
  ⟨by unfold ContinuousMultipleChoiceKnapsack.WellFormed; decide,
    [(1, 1)], by simp, [1], rfl, by norm_num, by norm_num, by norm_num⟩

/-- The restriction to blocks of at most two elements rejects the three-element block. -/
example : ¬ WellFormed (([[(1, 1), (1, 1), (1, 1)]], 1, 1) :
      ContinuousMultipleChoiceKnapsackInstance) ∧
    continuousMultipleChoiceKnapsackTwoElementBlocksDec (bitEncode (([[(1, 1), (1, 1), (1, 1)]],
      1, 1) : ContinuousMultipleChoiceKnapsackInstance)) = false := by
  have hw : ¬ WellFormed (([[(1, 1), (1, 1), (1, 1)]], 1, 1) :
      ContinuousMultipleChoiceKnapsackInstance) := fun h => absurd h.2 (by decide)
  exact ⟨hw, by simp [continuousMultipleChoiceKnapsackTwoElementBlocksDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : continuousMultipleChoiceKnapsackTwoElementBlocksDec [true] = false := by
  have h : bitDecode (α := ContinuousMultipleChoiceKnapsackInstance) [true] = none := rfl
  simp [continuousMultipleChoiceKnapsackTwoElementBlocksDec, h]

end MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackTwoElementBlocks
