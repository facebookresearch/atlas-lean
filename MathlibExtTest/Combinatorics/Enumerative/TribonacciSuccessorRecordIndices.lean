/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Combinatorics.Enumerative.TribonacciSuccessorRecordIndices

namespace MetaMathlibExt

private def smallWord : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [0, 1]
  | 3 => [1, 1]
  | _ => [0, 0, 1]

private theorem smallWord_repr (n : ℕ) (hn : n ≤ 4) : IsTribonacciRepr (smallWord n) n := by
  interval_cases n <;> exact ⟨by simp [smallWord], by decide, by decide⟩

private def smallOut (n : ℕ) : ℕ := tribonacciValue (0 :: smallWord n)

private theorem out_zero : smallOut 0 = 0 := by decide
private theorem out_one : smallOut 1 = 2 := by decide
private theorem out_two : smallOut 2 = 4 := by decide
private theorem out_three : smallOut 3 = 6 := by decide
private theorem out_four : smallOut 4 = 7 := by decide

private theorem record_one {α : ℝ} (hu : α ≤ 19 / 10) (m : ℕ) (hm : m < 1) :
    (smallOut m : ℝ) - α * m < smallOut 1 - α * (↑(1 : ℕ) : ℝ) := by
  interval_cases m
  norm_num [out_zero, out_one]
  linarith only [hu]

private theorem record_four {α : ℝ} (hl : 9 / 5 ≤ α) (m : ℕ) (hm : m < 4) :
    (smallOut 4 : ℝ) - α * (↑(4 : ℕ) : ℝ) < smallOut m - α * m := by
  interval_cases m <;>
    norm_num [out_zero, out_one, out_two, out_three, out_four] <;> linarith only [hl]

-- These five actual representations witness a positive record at 1 (digit 0)
-- and a negative record at 4 (digit 2). The slope is a root, not an approximation.
example : ∃ α : ℝ, α ^ 3 = α ^ 2 + α + 1 ∧
    ((smallWord 1).getD 0 0 = 1 ∧
      (∀ m < 1, (smallOut m : ℝ) - α * m < smallOut 1 - α * (↑(1 : ℕ) : ℝ)) ∧
      0 < (tribonacci (0 + 4) : ℝ) - α * tribonacci (0 + 3)) ∧
    ((smallWord 4).getD 2 0 = 1 ∧
      (∀ m < 4, (smallOut 4 : ℝ) - α * (↑(4 : ℕ) : ℝ) < smallOut m - α * m) ∧
      (tribonacci (2 + 4) : ℝ) - α * tribonacci (2 + 3) < 0) := by
  let f (x : ℝ) := x ^ 3 - (x ^ 2 + x + 1)
  have hc : Continuous f :=
    (continuous_id.pow 3).sub ((continuous_id.pow 2).add continuous_id |>.add continuous_const)
  obtain ⟨α, hα, hz⟩ := intermediate_value_Icc (a := (9 / 5 : ℝ)) (b := 19 / 10)
    (by norm_num) hc.continuousOn (show 0 ∈ Set.Icc (f (9 / 5)) (f (19 / 10)) by
      constructor <;> norm_num [f])
  refine ⟨α, sub_eq_zero.mp hz, ⟨by decide, record_one hα.2, ?_⟩,
    ⟨by decide, record_four hα.1, ?_⟩⟩
  · norm_num [show tribonacci (0 + 4) = 2 by decide, show tribonacci (0 + 3) = 1 by decide]
    linarith [hα.2]
  · norm_num [show tribonacci (2 + 4) = 7 by decide, show tribonacci (2 + 3) = 4 by decide]
    linarith [hα.1]

-- Exercise the proved API on both branches using the finite prefixes above.
example (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1) (hl : 9 / 5 ≤ α) (hu : α ≤ 19 / 10)
    (S : ℕ → List ℕ) (hS : ∀ n, IsTribonacciRepr (S n) n) :
    (0 < (tribonacci 4 : ℝ) - α * tribonacci 3) ∧
      (tribonacci 6 : ℝ) - α * tribonacci 5 < 0 := by
  let R (n : ℕ) := if n ≤ 4 then smallWord n else S n
  have hR (n : ℕ) : IsTribonacciRepr (R n) n := by
    by_cases hn : n ≤ 4
    · simpa only [R, ite_eq_left hn] using smallWord_repr n hn
    · simpa only [R, ite_eq_right hn] using hS n
  have hOut (n : ℕ) (hn : n ≤ 4) : tribonacciValue (0 :: R n) = smallOut n := by
    simp only [R, ite_eq_left hn, smallOut]
  have hi : (R 1).getD 0 0 = 1 := by
    change (smallWord 1).getD 0 0 = 1
    decide
  have hj : (R 4).getD 2 0 = 1 := by
    change (smallWord 4).getD 2 0 = 1
    decide
  constructor
  · refine (tribonacciSucc_record_indices α hα R hR 1 0 hi).1 ⟨by decide, fun m hm => ?_⟩
    rw [hOut 1 (by decide), hOut m (by omega)]
    exact record_one hu m hm
  · refine (tribonacciSucc_record_indices α hα R hR 4 2 hj).2 ⟨by decide, fun m hm => ?_⟩
    rw [hOut 4 (by decide), hOut m (by omega)]
    exact record_four hl m hm

end MetaMathlibExt
