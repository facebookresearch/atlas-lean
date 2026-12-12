/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LargeZsigmondyPrimesPadicValIntHomogenizedCyclotomicOdd
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for odd-prime valuations of homogenized cyclotomic values

The arguments `13` and `5` have least exponent `2` modulo `3`. The three cases give
valuations `2`, `1`, and `0` at indices `2`, `6`, and `4`, respectively.
-/

namespace MathlibExtTest.NumberTheory.LargeZsigmondyPrimesPadicValIntHomogenizedCyclotomicOdd

open MetaMathlibExt

private theorem least_exponent (m : ℕ) (hm : 0 < m) (hm2 : m < 2) :
    ¬ (3 : ℤ) ∣ (13 : ℤ) ^ m - (5 : ℤ) ^ m := by
  have : m = 1 := by omega
  subst m
  norm_num

example : padicValInt 3 (homogenizedCyclotomic 2 13 5) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h := padicValInt_homogenizedCyclotomic_odd (n := 2)
    (by norm_num : 0 < 5) (by norm_num : 5 < 13) (by norm_num)
    (by norm_num : Nat.Prime 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : 0 < 2) (by norm_num) least_exponent
  have hv : padicValInt 3 (homogenizedCyclotomic 2 13 5) =
      padicValInt 3 ((13 : ℤ) ^ 2 - (5 : ℤ) ^ 2) := h.1 rfl
  rw [hv]
  have hlo := ((padicValInt_dvd_iff (p := 3) 2 ((13 : ℤ) ^ 2 - (5 : ℤ) ^ 2)).mp
    (by norm_num)).resolve_left (by norm_num)
  have hhi : ¬ 3 ≤ padicValInt 3 ((13 : ℤ) ^ 2 - (5 : ℤ) ^ 2) := by
    intro hh
    have hd := (padicValInt_dvd_iff (p := 3) 3 ((13 : ℤ) ^ 2 - (5 : ℤ) ^ 2)).mpr (Or.inr hh)
    norm_num at hd
  omega

example : padicValInt 3 (homogenizedCyclotomic 6 13 5) = 1 := by
  have h := padicValInt_homogenizedCyclotomic_odd (n := 6)
    (by norm_num : 0 < 5) (by norm_num : 5 < 13) (by norm_num)
    (by norm_num : Nat.Prime 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : 0 < 2) (by norm_num) least_exponent
  exact h.2.1 ⟨1, by norm_num, by norm_num⟩

example : padicValInt 3 (homogenizedCyclotomic 4 13 5) = 0 := by
  have h := padicValInt_homogenizedCyclotomic_odd (n := 4)
    (by norm_num : 0 < 5) (by norm_num : 5 < 13) (by norm_num)
    (by norm_num : Nat.Prime 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : 0 < 2) (by norm_num) least_exponent
  apply h.2.2 (by norm_num)
  rintro ⟨β, hβ, heq⟩
  have hd : 3 ∣ 3 ^ β * 2 := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) 2
  rw [← heq] at hd
  norm_num at hd

end MathlibExtTest.NumberTheory.LargeZsigmondyPrimesPadicValIntHomogenizedCyclotomicOdd
