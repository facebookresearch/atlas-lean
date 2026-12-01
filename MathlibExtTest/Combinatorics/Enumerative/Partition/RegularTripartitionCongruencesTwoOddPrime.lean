/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesTwo
import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCountComparison

open MetaMathlibExt

-- If n lies strictly between consecutive triangular numbers, the tuple count is even.
private theorem count_even_between_triangular {n k : ℕ}
    (h₁ : (k + 1).choose 2 < n) (h₂ : n < (k + 2).choose 2) :
    regularTripartitionCount 2 n % 2 = 0 := by
  rw [regularTripartitionCount_eq_tripleRegularPartitionCount]
  by_contra hn
  obtain ⟨m, hm⟩ := (tripleTwo_odd_iff_triangular n).mp (by omega)
  have ht : n = (m + 1).choose 2 := by
    simpa only [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (m + 1) m] using hm
  by_cases hmk : m ≤ k
  · have h : (m + 1).choose 2 ≤ (k + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    omega
  · have h := Nat.choose_le_choose 2 (show k + 2 ≤ m + 1 by omega)
    omega

-- Compute the progression indices independently, then check parity using consecutive triangles.
example : regularTripartitionCount 2 (9 * 3 ^ (2 * 0 + 1) * (3 * 0 + 1) +
    (9 * 3 ^ (2 * 0 + 2) - 1) / 8) % 2 = 0 := by
  rw [show 9 * 3 ^ (2 * 0 + 1) * (3 * 0 + 1) + (9 * 3 ^ (2 * 0 + 2) - 1) / 8 = 37 by decide]
  exact count_even_between_triangular (k := 8) (by decide) (by decide)

example : regularTripartitionCount 2 (9 * 5 ^ (2 * 0 + 1) * (5 * 0 + 1) +
    (9 * 5 ^ (2 * 0 + 2) - 1) / 8) % 2 = 0 := by
  rw [show 9 * 5 ^ (2 * 0 + 1) * (5 * 0 + 1) + (9 * 5 ^ (2 * 0 + 2) - 1) / 8 = 73 by decide]
  exact count_even_between_triangular (k := 11) (by decide) (by decide)

example : 2 ∣ regularTripartitionCount 2 37 :=
  regularTripartitionCount_two_odd_prime_even 3 0 0 1 (by decide) (by decide) (by decide) (by decide)
