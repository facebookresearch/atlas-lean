/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CompositionWeightedSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for weighted sums over compositions

The first values follow from the empty composition and the split by the first part. Unit weights
count compositions, and weights supported on the parts `1` and `2` satisfy the recurrence with
`a = b = 0`, which is then the Fibonacci recurrence.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.CompositionWeightedSum

open MetaMathlibExt

-- The only composition of `1` is `(1)`.
example (w : ℕ → ℤ) : compositionWeightedSum w 1 = w 1 := by
  rw [compositionWeightedSum_succ]
  simp [compositionWeightedSum_zero]

-- The compositions of `2` are `(2)` and `(1, 1)`.
example (w : ℕ → ℤ) : compositionWeightedSum w 2 = w 2 + w 1 ^ 2 := by
  have h1 : compositionWeightedSum w 1 = w 1 := by
    rw [compositionWeightedSum_succ]
    simp [compositionWeightedSum_zero]
  rw [compositionWeightedSum_succ]
  simp [Finset.sum_range_succ, compositionWeightedSum_zero, h1]
  ring

-- Unit weights count compositions: from the recurrence with `a = 1` and `b = 0`, there are
-- `8` compositions of `4`.
example : compositionWeightedSum (fun _ => (1 : ℤ)) 4 = 8 := by
  have h1 : compositionWeightedSum (fun _ => (1 : ℤ)) 1 = 1 := by
    rw [compositionWeightedSum_succ]
    simp [compositionWeightedSum_zero]
  have h2 : compositionWeightedSum (fun _ => (1 : ℤ)) 2 = 2 := by
    rw [compositionWeightedSum_succ]
    simp [Finset.sum_range_succ, compositionWeightedSum_zero, h1]
  have hrec (k : ℕ) := compositionWeightedSum_recurrence (fun _ => (1 : ℤ)) 1 0
    (fun _ _ => by ring) k
  have h3 := hrec 0
  have h4 := hrec 1
  norm_num at h3 h4
  rw [h4, h3, h2]
  norm_num

-- Weights `1` on the parts `1` and `2` and `0` on larger parts satisfy the hypothesis with
-- `a = b = 0`; the sums, which count the compositions into ones and twos, then satisfy the
-- Fibonacci recurrence.
example (k : ℕ) :
    compositionWeightedSum (fun j => if j = 1 ∨ j = 2 then (1 : ℤ) else 0) (k + 3) =
      compositionWeightedSum (fun j => if j = 1 ∨ j = 2 then (1 : ℤ) else 0) (k + 2) +
        compositionWeightedSum (fun j => if j = 1 ∨ j = 2 then (1 : ℤ) else 0) (k + 1) := by
  have h := compositionWeightedSum_recurrence
    (fun j => if j = 1 ∨ j = 2 then (1 : ℤ) else 0) 0 0
    (fun j hj => by
      simp
      omega) k
  simpa using h

-- The product over the list of parts is the product over the parts' positions.
example (w : ℕ → ℚ) (n : ℕ) :
    compositionWeightedSum w n = ∑ c : Composition n, ∏ i : Fin c.length, w (c.blocksFun i) :=
  compositionWeightedSum_eq_sum_prod w n

end MathlibExtTest.Combinatorics.Enumerative.CompositionWeightedSum
