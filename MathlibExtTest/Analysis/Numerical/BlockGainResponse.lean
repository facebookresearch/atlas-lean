/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.BlockGainResponse
import Mathlib.Tactic.NormNum

open BigOperators

private noncomputable def gain (n : ℕ) : ℝ := if n % 2 = 0 then 2 else 1 / 4

private noncomputable def response : ℕ → ℝ
  | 0 => 0
  | n + 1 => gain n * response n + 1

private theorem gain_nonneg (n : ℕ) : 0 ≤ gain n := by
  by_cases h : n % 2 = 0 <;> norm_num [gain, h]

private theorem gain_le_two (n : ℕ) : gain n ≤ 2 := by
  by_cases h : n % 2 = 0 <;> norm_num [gain, h]

private theorem alignedProduct (m : ℕ) : (∏ k ∈ Finset.range 2, gain (2 * m + k)) ≤ 1 / 2 := by
  have even : (2 * m + 0) % 2 = 0 := by omega
  have odd : (2 * m + 1) % 2 ≠ 0 := by omega
  rw [Finset.prod_range_succ (fun k ↦ gain (2 * m + k)) 1, Finset.prod_range_one]
  norm_num [gain, even, odd]

-- A block contracts even though its first gain exceeds one.
example : 1 < gain 0 := by norm_num [gain]

example (n : ℕ) : response n ≤ 72 := by
  have h := unit_response_le_of_aligned_block_products gain response
    (show (1 : ℝ) ≤ 2 by norm_num) gain_nonneg gain_le_two
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num) 2 (by decide)
    alignedProduct rfl (fun _ ↦ rfl) n
  norm_num at h
  exact h
