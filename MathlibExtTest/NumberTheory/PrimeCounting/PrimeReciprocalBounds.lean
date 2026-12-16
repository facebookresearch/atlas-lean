/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds

open scoped BigOperators

example (n : ℕ) :
    (∑ p ∈ Nat.primesLE (2 * n) \ Nat.primesLE n, Real.log p / p) ≤ 2 * Real.log 4 :=
  Nat.sum_primesLE_sdiff_log_div_le n

example : Real.log 3 / 3 ≤ 2 * Real.log 4 := by
  have hset : Nat.primesLE (2 * 2) \ Nat.primesLE 2 = {3} := by decide
  simpa only [hset, Finset.sum_singleton, Nat.cast_ofNat] using Nat.sum_primesLE_sdiff_log_div_le 2

example (n : ℕ) :
    (∑ p ∈ Nat.primesLE n, Real.log p / p) ≤ 8 * Real.log n :=
  Nat.sum_primesLE_log_div_le n

example : Real.log 2 / 2 ≤ 8 * Real.log 2 := by
  have hset : Nat.primesLE 2 = {2} := by decide
  simpa only [hset, Finset.sum_singleton, Nat.cast_ofNat] using Nat.sum_primesLE_log_div_le 2

example : (∑ p ∈ Nat.primesLE 1, Real.log p / p) ≤ 0 := by
  simpa only [Nat.cast_one, Real.log_one, mul_zero] using Nat.sum_primesLE_log_div_le 1

example {y z : ℝ} (hy : 1 < y) (hz : 1 ≤ z) :
    (∑ p ∈ Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊y⌋₊, (p : ℝ)⁻¹) ≤
      8 * Real.log z / Real.log y :=
  Nat.sum_primesLE_sdiff_inv_le_log_div hy hz

example :
    (∑ p ∈ Nat.primesLE ⌊(3 : ℝ)⌋₊ \ Nat.primesLE ⌊(3 / 2 : ℝ)⌋₊, (p : ℝ)⁻¹) ≤
      8 * Real.log 3 / Real.log (3 / 2) :=
  Nat.sum_primesLE_sdiff_inv_le_log_div (by norm_num) (by norm_num)

example :
    (∑ p ∈ Nat.primesLE ⌊(1 : ℝ)⌋₊ \ Nat.primesLE ⌊(3 : ℝ)⌋₊, (p : ℝ)⁻¹) ≤
      8 * Real.log 1 / Real.log 3 :=
  Nat.sum_primesLE_sdiff_inv_le_log_div (by norm_num) (by norm_num)

example {m h : ℕ} (hm : 2 ≤ m) (hhm : h ≤ m) :
    (∑ p ∈ Nat.primesLE (m + h) \ Nat.primesLE m, (p : ℝ)⁻¹) ≤
      ((h : ℝ) * (Real.log (m + h : ℕ) - Real.log h + 1)) / ((m : ℝ) * Real.log m) :=
  Nat.sum_primesLE_sdiff_inv_le_short_interval hm hhm

example : (3 : ℝ)⁻¹ ≤ (Real.log 3 + 1) / (2 * Real.log 2) := by
  have hset : Nat.primesLE (2 + 1) \ Nat.primesLE 2 = {3} := by decide
  simpa only [hset, Finset.sum_singleton, show 2 + 1 = (3 : ℕ) by decide,
    Nat.cast_ofNat, Nat.cast_one, Real.log_one, sub_zero, one_mul]
    using Nat.sum_primesLE_sdiff_inv_le_short_interval (m := 2) (h := 1) (by decide) (by decide)

example (m : ℕ) (hm : 2 ≤ m) :
    (∑ p ∈ Nat.primesLE (m + 0) \ Nat.primesLE m, (p : ℝ)⁻¹) ≤ 0 := by
  simpa only [Nat.cast_zero, zero_mul, zero_div] using
    Nat.sum_primesLE_sdiff_inv_le_short_interval (h := 0) hm (Nat.zero_le m)

/-- At the excluded lower endpoint `y = 1`, the sum over `(1, 2]` is positive and the bound is zero. -/
example :
    ¬ (∑ p ∈ Nat.primesLE ⌊(2 : ℝ)⌋₊ \ Nat.primesLE ⌊(1 : ℝ)⌋₊, (p : ℝ)⁻¹) ≤
      8 * Real.log 2 / Real.log 1 := by
  have hset : Nat.primesLE 2 \ Nat.primesLE 1 = {2} := by decide
  rw [Nat.floor_one, show ⌊(2 : ℝ)⌋₊ = 2 from Nat.floor_natCast (R := ℝ) 2, hset, Finset.sum_singleton,
    Real.log_one, div_zero]
  norm_num
