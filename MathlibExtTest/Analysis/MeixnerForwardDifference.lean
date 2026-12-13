/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.MeixnerForwardDifference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt

namespace MeixnerForwardDifferenceTest
open Meixner Real Finset

-- At c=1/4 the constants on the two sides of β=1 are different.
example (f : ℕ → ℝ) (hf : Summable fun k ↦ weight (1 / 4) (1 / 4) k * f k ^ 2) :
    Summable (fun k ↦ weight (1 / 4) (1 / 4) k * (f (k + 1) - f k) ^ 2) ∧
      seqNorm (1 / 4) (1 / 4) (fun k ↦ f (k + 1) - f k) ≤ 5 * seqNorm (1 / 4) (1 / 4) f := by
  have h := forwardDifference_bound (c := 1 / 4) (by constructor <;> norm_num) (by norm_num) f hf
  norm_num at h ⊢; exact h

example (f : ℕ → ℝ) (hf : Summable fun k ↦ weight (1 / 4) 2 k * f k ^ 2) :
    seqNorm (1 / 4) 2 (fun k ↦ f (k + 1) - f k) ≤ 3 * seqNorm (1 / 4) 2 f := by
  have h := (forwardDifference_bound (c := 1 / 4)
    (by constructor <;> norm_num) (by norm_num) f hf).2
  norm_num at h ⊢; exact h

-- For (1,−2,0,…) the terminal jump contributes one, giving squared norms 2 and 10.
example : let f (k : ℕ) : ℝ := if k = 0 then 1 else if k = 1 then -2 else 0
    seqNorm (1 / 4) 1 f = √2 ∧ seqNorm (1 / 4) 1 (fun k ↦ f (k + 1) - f k) = √10 := by
  let f (k : ℕ) : ℝ := if k = 0 then 1 else if k = 1 then -2 else 0
  have hz (k) (h : 2 ≤ k) : f k = 0 := by simp [f, show k ≠ 0 by omega, show k ≠ 1 by omega]
  constructor
  · change √(∑' k, weight (1 / 4) 1 k * f k ^ 2) = _
    rw [tsum_eq_sum (s := range 2) (fun k hk ↦ by
      rw [hz k (by simpa only [Finset.mem_range, not_lt] using hk)]; norm_num)]
    norm_num [Finset.sum_range_succ, f, weight]
  · change √(∑' k, weight (1 / 4) 1 k * (f (k + 1) - f k) ^ 2) = _
    rw [tsum_eq_sum (s := range 2) (fun k hk ↦ by
      have h : 2 ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
      rw [hz k h, hz (k + 1) (by omega)]; norm_num)]
    norm_num [Finset.sum_range_succ, f, weight]

-- The sharpness statement supplies finite-support witnesses arbitrarily close to the factor three.
example : ∃ (f : ℕ → ℝ) (N : ℕ), (∀ k > N, f k = 0) ∧ 0 < seqNorm (1 / 4) 1 f ∧
    (299 / 100) * seqNorm (1 / 4) 1 f < seqNorm (1 / 4) 1 (fun k ↦ f (k + 1) - f k) := by
  obtain ⟨f, N, tail, _, pos, strict⟩ := forwardDifference_sharp (c := 1 / 4) (C := 299 / 100)
    (by constructor <;> norm_num) (by norm_num)
  exact ⟨f, N, tail, pos, strict⟩

end MeixnerForwardDifferenceTest
