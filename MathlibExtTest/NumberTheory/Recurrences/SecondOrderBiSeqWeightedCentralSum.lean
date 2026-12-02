/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.SecondOrderBinomialSumsSecondOrderBiSeqSumCentralChooseMul

open Finset MetaMathlibExt

private abbrev U := secondOrderBiSeq 1 0 1
private abbrev V := secondOrderBiSeq 1 2 1

private theorem interval_one : Icc (-1 : ℤ) 1 = {-1, 0, 1} := by
  ext i
  simp only [mem_Icc, mem_insert, mem_singleton]
  omega

private theorem interval_two : Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} := by
  ext i
  simp only [mem_Icc, mem_insert, mem_singleton]
  omega

private def weighted (n : ℕ) (f g : ℤ → ℤ) (m r : ℤ) : ℤ :=
  ∑ k ∈ Icc (-(n : ℤ)) n, ((2 * n).choose (n + k).toNat : ℤ) * f (k + m) * g (k + r) * k

-- At the smallest positive width, the shift pair (0, 1) hits a negative index.
example : weighted 1 U U 0 1 = 1 ∧ weighted 1 V V 0 1 = 5 ∧
    weighted 1 U V 0 1 = 1 ∧ weighted 1 V U 0 1 = 1 := by
  rcases secondOrderBiSeq_small 1 0 1 with ⟨u0, u1, u2, um1⟩
  rcases secondOrderBiSeq_small 1 2 1 with ⟨v0, v1, v2, vm1⟩
  norm_num [weighted, U, V, interval_one, sum_insert, u0, u1, u2, um1, v0, v1, v2, vm1]

example : (1 : ℤ) * (1 ^ 2 + 4) ^ (1 - 1 : ℕ) * U 1 = 1 ∧
    (1 : ℤ) * (1 ^ 2 + 4) ^ (1 : ℕ) * U 1 = 5 ∧
    (1 : ℤ) * (1 ^ 2 + 4) ^ (1 - 1 : ℕ) * V 1 = 1 := by
  norm_num [U, V, (secondOrderBiSeq_small 1 0 1).2.1, (secondOrderBiSeq_small 1 2 1).2.1]

-- The next width also checks the recurrence one further step backwards.
example : weighted 2 U U 0 0 = 0 ∧ weighted 2 V V 0 0 = 0 ∧
    weighted 2 U V 0 0 = 20 ∧ weighted 2 V U 0 0 = 20 := by
  rcases secondOrderBiSeq_small 1 0 1 with ⟨u0, u1, u2, um1⟩
  rcases secondOrderBiSeq_small 1 2 1 with ⟨v0, v1, v2, vm1⟩
  have u := secondOrderBiSeq_add_two 1 0 1 (-2)
  have v := secondOrderBiSeq_add_two 1 2 1 (-2)
  have um2 : secondOrderBiSeq 1 0 1 (-2) = -1 := by norm_num [u0, um1] at u; omega
  have vm2 : secondOrderBiSeq 1 2 1 (-2) = 3 := by norm_num [v0, vm1] at v; omega
  norm_num [weighted, U, V, interval_two, sum_insert, u0, u1, u2, um1, um2,
    v0, v1, v2, vm1, vm2]

example : (2 : ℤ) * (1 ^ 2 + 4) ^ (2 - 1 : ℕ) * U 0 = 0 ∧
    (2 : ℤ) * (1 ^ 2 + 4) ^ (2 : ℕ) * U 0 = 0 ∧
    (2 : ℤ) * (1 ^ 2 + 4) ^ (2 - 1 : ℕ) * V 0 = 20 := by
  norm_num [U, V, (secondOrderBiSeq_small 1 0 1).1, (secondOrderBiSeq_small 1 2 1).1]

example : weighted 1 U V 0 1 = (1 : ℤ) * (1 ^ 2 + 4) ^ (1 - 1 : ℕ) * V 1 := by
  simpa only [weighted, U, V, zero_add, Nat.cast_one, one_mul] using
    (secondOrderBiSeq_sum_central_choose_mul_weighted 1 1 (by decide) 0 1).2.2.1
