/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.WeightedBinomialEvenStep
import Mathlib.Tactic.NormNum

/-! # Weighted Fibonacci binomial sums at a negative even stride -/

open MetaMathlibExt

-- At n=2, k=-2 and r=1 the j=1 and j=2 terms have indices -3 and -7.
example : 2 * ∑ j ∈ Finset.range 3,
    (j : ℝ) * (Nat.choose 2 j : ℝ) * (Int.fib (1 + 2 * (-2) * j) : ℝ) = 60 := by
  let L : ℤ → ℝ := fun m => (Int.fib (m - 1) : ℝ) + Int.fib (m + 1)
  have h := (lucas_fib_weighted_binomial_sum_even_step L (fun _ => rfl) 2 (-2) 1 ⟨-1, rfl⟩).2
  have hm₄ : Int.fib (-4) = -3 := by decide
  have hm₃ : Int.fib (-3) = 2 := by decide
  have hm₂ : Int.fib (-2) = -1 := by decide
  have hm₁ : Int.fib (-1) = 1 := by decide
  convert h using 1
  norm_num [L, hm₄, hm₃, hm₂, hm₁]
