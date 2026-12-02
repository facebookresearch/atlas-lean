/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasDoublingReciprocalSeries
import Mathlib.Tactic.NormNum

open MetaMathlibExt
open MathlibExt.NumberTheory.Recurrences.LucasDoublingReciprocalSeries

private theorem u1 : lucasU fibonacciLucasParams 1 = 1 := by
  rw [lucasU_fibonacciLucasParams]
  decide

private theorem u2 : lucasU fibonacciLucasParams 2 = 1 := by
  rw [lucasU_fibonacciLucasParams]
  decide

private theorem u4 : lucasU fibonacciLucasParams 4 = 3 := by
  rw [lucasU_fibonacciLucasParams]
  decide

private theorem v1 : lucasV fibonacciLucasParams 1 = 1 := by
  rw [lucasV_fibonacciLucasParams, lucasNumber_add_one_eq_fib_add_fib (m := 0)]
  decide

private theorem v2 : lucasV fibonacciLucasParams 2 = 3 := by
  rw [lucasV_fibonacciLucasParams, lucasNumber_add_one_eq_fib_add_fib (m := 1)]
  decide

private theorem v4 : lucasV fibonacciLucasParams 4 = 7 := by
  rw [lucasV_fibonacciLucasParams, lucasNumber_add_one_eq_fib_add_fib (m := 3)]
  decide

-- First allowed cutoff, odd starting index. Compute the sum independently of the correction.
example : (∑ j ∈ Finset.range 2, (2 : ℝ) ^ j *
    (lucasV fibonacciLucasParams (1 * 2 ^ j) : ℝ) /
      (lucasU fibonacciLucasParams (1 * 2 ^ j) : ℝ) ^ 2) = 7 := by
  norm_num [Finset.sum_range_succ, u1, u2, v1, v2]

example : ((-1 : ℝ) ^ 1 * 2 + (lucasV fibonacciLucasParams 1 : ℝ)) /
      (lucasU fibonacciLucasParams 1 : ℝ) ^ 2 +
    2 * (1 - (-1 : ℝ) ^ 1) * (lucasV fibonacciLucasParams 2 : ℝ) /
      (lucasU fibonacciLucasParams 2 : ℝ) ^ 2 = 11 := by
  norm_num [u1, u2, v1, v2]

example : (11 : ℝ) - 2 ^ (1 + 1 : ℕ) / (lucasU fibonacciLucasParams 2 : ℝ) ^ 2 = 7 := by
  norm_num [u2]

-- With even starting index, the parity-dependent term vanishes.
example : (∑ j ∈ Finset.range 2, (2 : ℝ) ^ j *
    (lucasV fibonacciLucasParams (2 * 2 ^ j) : ℝ) /
      (lucasU fibonacciLucasParams (2 * 2 ^ j) : ℝ) ^ 2) = 41 / 9 := by
  norm_num [Finset.sum_range_succ, u2, u4, v2, v4]

example : ((-1 : ℝ) ^ 2 * 2 + (lucasV fibonacciLucasParams 2 : ℝ)) /
      (lucasU fibonacciLucasParams 2 : ℝ) ^ 2 +
    2 * (1 - (-1 : ℝ) ^ 2) * (lucasV fibonacciLucasParams 4 : ℝ) /
      (lucasU fibonacciLucasParams 4 : ℝ) ^ 2 = 5 := by
  norm_num [u2, u4, v2, v4]

example : (5 : ℝ) - 2 ^ (1 + 1 : ℕ) / (lucasU fibonacciLucasParams 4 : ℝ) ^ 2 = 41 / 9 := by
  norm_num [u4]

example : HasSum (fun j : ℕ => (2 : ℝ) ^ j *
    (lucasV ⟨1, -1, by norm_num⟩ (1 * 2 ^ j) : ℝ) /
      (lucasU ⟨1, -1, by norm_num⟩ (1 * 2 ^ j) : ℝ) ^ 2)
      (((-1 : ℝ) ^ 1 * 2 + (lucasV ⟨1, -1, by norm_num⟩ 1 : ℝ)) /
        (lucasU ⟨1, -1, by norm_num⟩ 1 : ℝ) ^ 2 +
      2 * (1 - (-1 : ℝ) ^ 1) * (lucasV ⟨1, -1, by norm_num⟩ (2 * 1) : ℝ) /
        (lucasU ⟨1, -1, by norm_num⟩ (2 * 1) : ℝ) ^ 2) :=
  (sum_two_pow_lucasV_div_lucasU_sq_doubling 1 (by norm_num) 1 (by omega)).2
