/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CarlitzTypeSymbolicRecurrence
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt

open Finset

-- For q = 2 and coefficients (3, 0, 0, ...), compute t₀ and t₁ directly from the alternating sum.
private noncomputable def testValue (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * (if k = 0 then 3 else 0)

-- With r = 0, n = 1 and P = 0 the weighted sum and the right side are both -3.
example : (∑ j ∈ range 2, (Nat.choose 1 j : ℝ) * 2 ^ j * testValue j) = -3 ∧
    testValue 1 = -3 := by
  constructor <;> norm_num [testValue, sum_range_succ]

-- Use the public recurrence on a sequence with the same nonzero free coefficient a₀.
example (T : ℕ → ℝ → ℝ) (hT : IsCarlitzTypeWith 2 T (fun k => if k = 0 then 3 else 0)) :
    T 1 0 = -3 := by
  have h := carlitzType_symbolic_recurrence 2 (by norm_num) (by norm_num) 0 0
    (fun k => if k = 0 then 3 else 0) (by
      intro k
      by_cases hk : k = 0
      · simp [hk, qBracket_zero]
      · simp [hk]) T hT 1 (by simp)
  have h₀ := hT.apply_zero 0
  norm_num [sum_range_succ] at h h₀
  linarith

end MetaMathlibExt
