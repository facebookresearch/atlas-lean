/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.KTupleRegularPartitions
import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesTwo

open MetaMathlibExt

-- Compare the antidiagonal count with the independent recursive tuple count.
private theorem count_eq_tuple_count (n : ℕ) :
    regularTripartitionCount 2 n = tripleRegularPartitionCount 2 n := by
  have hone (a : ℕ) : kTupleRegularPartitionCount 2 1 a = lRegularPartitionCount 2 a := by
    rw [kTupleRegularPartitionCount_succ]
    simp only [kTupleRegularPartitionCount_zero, Nat.sub_eq_zero_iff_le, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hba
      have hab : ¬ a ≤ b := by have := Finset.mem_range.mp hb; omega
      simp [hab]
    · simp
  simp only [regularTripartitionCount, tripleRegularPartitionCount,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, kTupleRegularPartitionCount_succ 2 2,
    kTupleRegularPartitionCount_succ 2 1, hone, Nat.Partition.restricted,
    lRegularPartitionCount, Finset.mul_sum, mul_assoc]

-- If n lies strictly between consecutive triangular numbers, the tuple count is even.
private theorem count_even_between_triangular {n k : ℕ}
    (h₁ : (k + 1).choose 2 < n) (h₂ : n < (k + 2).choose 2) :
    regularTripartitionCount 2 n % 2 = 0 := by
  rw [count_eq_tuple_count]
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
