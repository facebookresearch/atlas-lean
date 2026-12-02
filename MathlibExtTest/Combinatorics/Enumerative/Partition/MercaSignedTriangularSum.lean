/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.Partition.MercaSignedTriangularSum

open MetaMathlibExt

-- At index zero the gap is even but the weight is zero; the positive part size leaves an odd gap.
example :
    ∑ k ∈ (Finset.range 5).filter (fun k => k * (k + 1) / 2 ≤ 4),
      (-1 : ℤ) ^ (k * (k + 1) / 2) * (sumDistinctPartsModEq 3 0 (4 - k * (k + 1) / 2) : ℤ) = 0 := by
  rw [sumDistinctPartsModEq_triangular_eq_distinct_half 3 0 4 (by decide)]
  norm_num [Finset.sum_filter, Finset.sum_range_succ, Nat.even_iff]

-- The odd gap at part size 1 vanishes, while the gap of 2 at part size 4 counts the partition of 1.
example :
    ∑ k ∈ (Finset.range 7).filter (fun k => k * (k + 1) / 2 ≤ 6),
      (-1 : ℤ) ^ (k * (k + 1) / 2) * (sumDistinctPartsModEq 3 1 (6 - k * (k + 1) / 2) : ℤ) = 4 := by
  rw [sumDistinctPartsModEq_triangular_eq_distinct_half 3 1 6 (by decide)]
  norm_num [Finset.sum_filter, Finset.sum_range_succ, Nat.even_iff, Nat.Partition.distincts]

private noncomputable def oddTriangularSum (n : ℕ) : ℤ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n),
    (-1 : ℤ) ^ ((k + 1) / 2) * (overpartitionOddPartsCount (n - k * (k + 1) / 2) : ℤ)

private def triangularIndicator (n : ℕ) : ℤ :=
  if n ∈ (Finset.range (n + 1)).image (fun m => m * (m + 1) / 2) then 1 else 0

-- At degree zero the entire convolution is the empty overpartition term.
example : oddTriangularSum 0 = 1 ∧ triangularIndicator 0 = 1 := by
  constructor
  · rw [oddTriangularSum, show (Finset.range 1).filter (fun k => k * (k + 1) / 2 ≤ 0) =
        {0} by decide]
    norm_num [overpartitionOddPartsCount_zero]
  · decide

-- Use the square recurrence to compute small counts without the triangular recurrence.
private theorem oddCount_small_step (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 6) :
    (overpartitionOddPartsCount n : ℤ) = 2 * overpartitionOddPartsCount (n - 2) +
      if n = 4 then 2 else 0 := by
  have h := overpartitionOdd_square_recurrence n
  have hs : (Finset.Icc 1 n).filter (fun k : ℕ => 2 * k ^ 2 ≤ n) = {1} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hk, _⟩, hkn⟩
      by_contra hne
      have : 2 ≤ k := by omega
      nlinarith
    · rintro rfl
      norm_num [show 1 ≤ n by omega, hn]
  have ht : n ∈ (Finset.Icc 1 n).image (fun m : ℕ => m ^ 2) ↔ n = 4 := by
    constructor
    · intro h
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
      have hm₁ := (Finset.mem_Icc.mp hm).1
      have hm₂ : m ≤ 2 := by
        by_contra h
        have : 3 ≤ m := by omega
        nlinarith
      interval_cases m <;> norm_num at *
    · rintro rfl
      decide
  simp [hs, ht, show n ≠ 0 by omega] at h
  split_ifs at h ⊢ <;> linarith

-- Degree two has weights +1 and -1 and is not triangular.
example : oddTriangularSum 2 = 0 ∧ triangularIndicator 2 = 0 := by
  have h₁ := overpartitionOdd_square_recurrence 1
  rw [show (Finset.Icc 1 1).filter (fun k : ℕ => 2 * k ^ 2 ≤ 1) = ∅ by decide] at h₁
  norm_num at h₁
  have h₂ := oddCount_small_step 2 (by decide) (by decide)
  norm_num [overpartitionOddPartsCount_zero] at h₂
  constructor
  · simp only [oddTriangularSum]
    rw [show (Finset.range 3).filter (fun k => k * (k + 1) / 2 ≤ 2) = {0, 1} by decide]
    norm_num [Finset.sum_insert, h₁, h₂]
  · decide

-- At the triangular degree six the first four signs are +, -, -, +.
example : oddTriangularSum 6 = 1 ∧ triangularIndicator 6 = 1 := by
  have h₁ := overpartitionOdd_square_recurrence 1
  rw [show (Finset.Icc 1 1).filter (fun k : ℕ => 2 * k ^ 2 ≤ 1) = ∅ by decide] at h₁
  norm_num at h₁
  have h₂ := oddCount_small_step 2 (by decide) (by decide)
  have h₃ := oddCount_small_step 3 (by decide) (by decide)
  norm_num [h₁, overpartitionOddPartsCount_zero] at h₂ h₃
  have h₄ := oddCount_small_step 4 (by decide) (by decide)
  have h₅ := oddCount_small_step 5 (by decide) (by decide)
  norm_num [h₂, h₃] at h₄ h₅
  have h₆ := oddCount_small_step 6 (by decide) (by decide)
  norm_num [h₄] at h₆
  constructor
  · simp only [oddTriangularSum]
    rw [show (Finset.range 7).filter (fun k => k * (k + 1) / 2 ≤ 6) = {0, 1, 2, 3} by decide]
    norm_num [Finset.sum_insert, h₃, h₅, h₆, overpartitionOddPartsCount_zero]
  · decide

example : oddTriangularSum 6 = triangularIndicator 6 :=
  overpartitionOdd_triangular_recurrence 6
