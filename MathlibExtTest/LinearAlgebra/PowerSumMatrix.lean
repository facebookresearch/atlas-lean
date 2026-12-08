/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.LinearAlgebra.PowerSumMatrix
import Mathlib.Algebra.BigOperators.Intervals

open MathlibExt.LinearAlgebra.PowerSumMatrixWanted

-- At k = 1 only the constant weight remains, giving the triangular sum for all n.
example (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) = (n + 1 : ℝ) * n / 2 := by
  have h := sum_pow_eq_W_formula n 1 le_rfl
  simpa [Finset.sum_range_succ, Nat.card_Icc, mul_div_right_comm] using h

-- Check the alternating weights through the top index r = 2, including the odd midpoint.
example : ∑ i ∈ Finset.Icc 1 (3 : ℕ), (i : ℝ) ^ 4 = 98 := by
  rw [sum_pow_eq_W_formula 3 4 (by decide)]
  norm_num [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide, Finset.sum_range_succ,
    Nat.choose]

-- At the smallest admissible m, both formulas recover the classical trace identities.
example (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (M ^ 2).trace = M.trace ^ 2 - 2 * M.det ∧
      (M ^ 3).trace = M.trace ^ 3 - 3 * M.det * M.trace := by
  obtain ⟨he, ho⟩ := trace_pow_two M 1 le_rfl
  norm_num [Finset.sum_range_succ, Nat.factorial] at he ho
  constructor
  · rw [he]
    ring
  · rw [ho]
    ring

-- With zero trace, only the top coefficient survives in the even formula.
example (M : Matrix (Fin 2) (Fin 2) ℝ) (ht : M.trace = 0) :
    (M ^ 4).trace = 2 * M.det ^ 2 ∧ (M ^ 5).trace = 0 := by
  obtain ⟨he, ho⟩ := trace_pow_two M 2 (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial, ht] at he ho
  refine ⟨?_, ho⟩
  rw [he]
  ring
