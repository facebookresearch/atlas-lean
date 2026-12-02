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

-- Compute the left side for q = 2, r = 1, n = d = 0 and N = 2.
example : (∑ k ∈ range 2, (2 : ℝ) ^ (1 * k) * qBracket 2 k ^ (0 - 0 : ℕ)) = 3 := by
  norm_num [sum_range_succ]

-- Compute the endpoints independently, using only the public zeroth-term formula.
example (T : ℕ → ℝ → ℝ)
    (hT : IsCarlitzTypeWith 2 T fun k =>
      (2 - 1) ^ ((0 : ℤ) - 1) * (k.descFactorial 0 : ℝ) / qBracket 2 ((k + 1 - 0 : ℕ) : ℝ)) :
    ((2 : ℝ) ^ ((1 - 0) * 2 : ℕ) * T 0 2 - T 0 0) / ((0 : ℕ).descFactorial 0 : ℝ) = 3 := by
  rw [hT.apply_zero 2, hT.apply_zero 0]
  norm_num [qBracket_one (show (2 : ℝ) ≠ 1 by norm_num)]

-- Client: at r = d = n = 1 the coefficient with index zero has a zero denominator.
example (T : ℕ → ℝ → ℝ)
    (hT : IsCarlitzTypeWith 2 T fun k =>
      (2 - 1) ^ ((1 : ℤ) - 1) * (k.descFactorial 1 : ℝ) / qBracket 2 ((k + 1 - 1 : ℕ) : ℝ)) :
    T 1 2 - T 1 0 = 3 := by
  have h := sum_qpow_mul_qBracket_pow_sub 2 (by norm_num) (by norm_num) 1 1 1 2
    (by decide) (by decide) (by decide) T hT
  norm_num [sum_range_succ, Nat.descFactorial_succ] at h
  exact h.symm

end MetaMathlibExt
