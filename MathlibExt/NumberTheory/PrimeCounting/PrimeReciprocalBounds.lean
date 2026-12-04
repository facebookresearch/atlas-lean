/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.Chebyshev

/-!
# Elementary bounds on sums of prime reciprocals

Chebyshev's bound gives a uniform estimate for the logarithmically weighted reciprocal
sum on a dyadic interval, and hence estimates for initial sums and for real intervals.
For short integer intervals, a binomial coefficient gives a bound that depends on the
interval length.

The proofs are adapted from the Formal-Math repository's formalization of A. Granville,
D. Koukoulopoulos, and K. Matomäki, *When the sieve works* (2012), arXiv:1205.0413.
-/

public section

open scoped BigOperators

namespace Nat

/-- The sum of `log p / p` over primes in `(n, 2 * n]` is at most `2 * log 4`. -/
theorem sum_primesLE_sdiff_log_div_le (n : ℕ) :
    (∑ p ∈ primesLE (2 * n) \ primesLE n, Real.log p / p) ≤ 2 * Real.log 4 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [mul_zero, Finset.sdiff_self, Finset.sum_empty]
    positivity
  have hn' : (0 : ℝ) < n := cast_pos.mpr (pos_of_ne_zero hn)
  calc
    _ ≤ ∑ p ∈ primesLE (2 * n) \ primesLE n, Real.log p / n := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨hp, hpn⟩ := Finset.mem_sdiff.mp hp
      have hnp : n ≤ p := (lt_of_not_ge fun h ↦ hpn (mem_primesLE.mpr ⟨h, prime_of_mem_primesLE hp⟩)).le
      exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) hn' (cast_le.mpr hnp)
    _ ≤ ∑ p ∈ primesLE (2 * n), Real.log p / n :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun p _ _ ↦ div_nonneg (Real.log_natCast_nonneg p) hn'.le)
    _ ≤ _ := by
      rw [← Finset.sum_div, ← Chebyshev.theta_eq_sum_primesLE_log, div_le_iff₀ hn']
      convert Chebyshev.theta_le_log4_mul_x (x := (↑(2 * n) : ℝ)) (cast_nonneg _) using 1
      push_cast
      ring

private theorem sum_primesLE_two_pow_log_div_le (k : ℕ) :
    (∑ p ∈ primesLE (2 ^ k), Real.log p / p) ≤ 2 * Real.log 4 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : primesLE (2 ^ k) ⊆ primesLE (2 * 2 ^ k) := primesLE_mono (by omega)
    have hsum := Finset.sum_sdiff hsub (f := fun p : ℕ ↦ Real.log p / p)
    have hdyadic := sum_primesLE_sdiff_log_div_le (2 ^ k)
    rw [pow_succ', ← hsum, cast_succ]
    linarith

/-- The sum of `log p / p` over primes at most `n` is at most `8 * log n`. -/
theorem sum_primesLE_log_div_le (n : ℕ) :
    (∑ p ∈ primesLE n, Real.log p / p) ≤ 8 * Real.log n := by
  by_cases hn : n < 2
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · simp
    · simp
  let k := Nat.log 2 n + 1
  have hnk : n ≤ 2 ^ k := (lt_pow_succ_log_self (b := 2) (by norm_num) n).le
  have hsum : (∑ p ∈ primesLE n, Real.log p / p) ≤ 2 * Real.log 4 * k := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (primesLE_mono hnk) ?_).trans
      (sum_primesLE_two_pow_log_div_le k)
    exact fun p _ _ ↦ div_nonneg (Real.log_natCast_nonneg p) (cast_nonneg _)
  have hk : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have hp : 2 ^ Nat.log 2 n ≤ n := pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity : 0 < ((2 ^ Nat.log 2 n : ℕ) : ℝ))
      (show ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast hp)
    simpa only [cast_pow, cast_ofNat, Real.log_pow] using hlog
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n by omega))
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    convert Real.log_pow (x := (2 : ℝ)) 2 using 1
    norm_num
  apply hsum.trans
  dsimp only [k]
  rw [cast_add, cast_one, hlog4]
  nlinarith only [hk, hlogn]

/-- The sum of `1 / p` over primes in a real interval `(y, z]` is at most
`8 * log z / log y` when `1 < y` and `1 ≤ z`. -/
theorem sum_primesLE_sdiff_inv_le_log_div {y z : ℝ} (hy : 1 < y) (hz : 1 ≤ z) :
    (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (p : ℝ)⁻¹) ≤ 8 * Real.log z / Real.log y := by
  have hlogy : 0 < Real.log y := Real.log_pos hy
  have hf : 1 ≤ ⌊z⌋₊ := (one_le_floor_iff z).mpr hz
  calc
    _ ≤ ∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (Real.log p / p) / Real.log y := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨hp, hpy⟩ := Finset.mem_sdiff.mp hp
      have hyp : y < (p : ℝ) := lt_of_floor_lt
        (lt_of_not_ge fun h ↦ hpy (mem_primesLE.mpr ⟨h, prime_of_mem_primesLE hp⟩))
      have hlog := Real.log_le_log (zero_lt_one.trans hy) hyp.le
      rw [le_div_iff₀ hlogy, div_eq_mul_inv, mul_comm (p : ℝ)⁻¹]
      exact mul_le_mul_of_nonneg_right hlog (inv_nonneg.mpr (cast_nonneg _))
    _ ≤ ∑ p ∈ primesLE ⌊z⌋₊, (Real.log p / p) / Real.log y :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun p _ _ ↦
        div_nonneg (div_nonneg (Real.log_natCast_nonneg p) (cast_nonneg _)) hlogy.le)
    _ ≤ 8 * Real.log ⌊z⌋₊ / Real.log y := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (sum_primesLE_log_div_le _) hlogy.le
    _ ≤ _ := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.log_le_log (cast_pos.mpr hf) (floor_le (zero_le_one.trans hz))) (by norm_num)) hlogy.le

/-- The sum of `1 / p` over primes in `(m, m + h]` is at most
`h * (log (m + h) - log h + 1) / (m * log m)` when `2 ≤ m` and `h ≤ m`. -/
theorem sum_primesLE_sdiff_inv_le_short_interval {m h : ℕ} (hm : 2 ≤ m) (hhm : h ≤ m) :
    (∑ p ∈ primesLE (m + h) \ primesLE m, (p : ℝ)⁻¹) ≤
      ((h : ℝ) * (Real.log (m + h : ℕ) - Real.log h + 1)) / ((m : ℝ) * Real.log m) := by
  have hmpos : 0 < (m : ℝ) := cast_pos.mpr (by omega)
  have hlogm : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hden : 0 < (m : ℝ) * Real.log m := mul_pos hmpos hlogm
  have hsub : primesLE m ⊆ primesLE (m + h) := primesLE_mono (le_add_right _ _)
  have hchoose : 0 < (m + h).choose h := choose_pos (le_add_left _ _)
  have hlogs : (∑ p ∈ primesLE (m + h) \ primesLE m, Real.log p) ≤ Real.log ((m + h).choose h) := by
    rw [Finset.sum_sdiff_eq_sub hsub, ← Chebyshev.theta_eq_sum_primesLE_log, ← Chebyshev.theta_eq_sum_primesLE_log]
    simp only [Chebyshev.theta_eq_log_primorial, floor_natCast]
    have hprim := primorial_add_le hhm
    rw [choose_symm_add (a := m) (b := h)] at hprim
    have hlog := Real.log_le_log (cast_pos.mpr (primorial_pos _)) (by exact_mod_cast hprim :
      (primorial (m + h) : ℝ) ≤ (primorial m : ℝ) * ((m + h).choose h : ℝ))
    rw [Real.log_mul (cast_ne_zero.mpr (primorial_ne_zero _)) (cast_ne_zero.mpr hchoose.ne')] at hlog
    linarith
  have hlogChoose := Real.log_le_log (cast_pos.mpr hchoose)
    (choose_le_pow_div h (m + h) : ((m + h).choose h : ℝ) ≤ ((m + h : ℕ) : ℝ) ^ h / h.factorial)
  rw [Real.log_div (pow_ne_zero _ (cast_ne_zero.mpr (by omega))) (cast_ne_zero.mpr (factorial_ne_zero _)),
    Real.log_pow] at hlogChoose
  have hfac := Real.le_sum_log_nat h
  rw [Real.sum_log_eq_log_factorial] at hfac
  calc
    _ ≤ ∑ p ∈ primesLE (m + h) \ primesLE m, Real.log p / ((m : ℝ) * Real.log m) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨hp, hpm⟩ := Finset.mem_sdiff.mp hp
      have hmp : (m : ℝ) ≤ p := cast_le.mpr
        (lt_of_not_ge fun hl ↦ hpm (mem_primesLE.mpr ⟨hl, prime_of_mem_primesLE hp⟩)).le
      have hpp : 0 < (p : ℝ) := hmpos.trans_le hmp
      rw [inv_eq_one_div, div_le_div_iff₀ hpp hden, one_mul, mul_comm (Real.log p)]
      exact mul_le_mul hmp (Real.log_le_log hmpos hmp) hlogm.le hpp.le
    _ ≤ Real.log ((m + h).choose h) / ((m : ℝ) * Real.log m) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hlogs hden.le
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hden.le
      linarith only [hlogChoose, hfac]

end Nat
