/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Enumerative.RestrictedSmoothCapacityZero

namespace MetaMathlibExt

open Polynomial

-- These are four distinct words, including a word with a final descent.
example : ∀ w ∈ ({![1, 2, 2, 2, 3], ![1, 2, 2, 3, 3], ![1, 2, 3, 3, 3], ![1, 2, 3, 4, 3]} :
      Finset (Fin 5 → ℕ)), w ∈ wordsEndingIn (restrictedSmoothWords 5) 3 ∧ wordCapacity w = 0 := by
  decide

-- Counting all restricted smooth words ending in 3 would also include this valley.
example : ![1, 2, 3, 2, 3] ∈ wordsEndingIn (restrictedSmoothWords 5) 3 ∧
    wordCapacity ![1, 2, 3, 2, 3] = 1 := by decide

example : (restrictedSmoothCapacityDist 5 3).eval 0 = 4 := by
  rw [restrictedSmoothCapacityDist_eval_zero 5 3 (by decide) (by decide)]
  decide

example : (restrictedSmoothCapacityDist 3 3).eval 0 = 1 := by
  rw [restrictedSmoothCapacityDist_eval_zero 3 3 (by decide) (by decide)]
  decide

-- This is not the pure-power formula 2^(n-i): there are three words, not two.
example : (restrictedSmoothCapacityDist 5 4).eval 0 = 3 := by
  rw [restrictedSmoothCapacityDist_eval_zero 5 4 (by decide) (by decide)]
  decide

-- The smooth word 1123 has capacity zero, but is not restricted.
example : ![1, 1, 2, 3] ∈ wordsEndingIn (smoothWords 4) 3 ∧
    ![1, 1, 2, 3] ∉ wordsEndingIn (restrictedSmoothWords 4) 3 ∧
    wordCapacity ![1, 1, 2, 3] = 0 := by decide

-- Evaluate the defining sums, without using the formula under test.
example : (restrictedSmoothCapacityDist 4 3).eval 0 < (smoothCapacityDist 4 3).eval 0 := by
  simp only [restrictedSmoothCapacityDist, smoothCapacityDist, capacityDist, eval_finsetSum,
    eval_pow, eval_X, zero_pow_eq]
  decide

end MetaMathlibExt
