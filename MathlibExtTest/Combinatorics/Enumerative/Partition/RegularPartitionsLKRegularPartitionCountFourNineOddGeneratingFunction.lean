/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLKRegularPartitionCountFourNineOddGeneratingFunction

/-!
# Tests for the odd `(4, 9)`-regular partition generating function

Recover the quotient formulation and extract a coefficient whose partition indices include
both forbidden part sizes.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of
Kathiravan, Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of
Integer Sequences 28 (2025), Article 25.6.1.
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace RegularPartitionsLKRegularPartitionCountFourNineOddGeneratingFunction

local notation "𝔣" => qEulerProduct

example :
    mk (fun n => (regularPartitionCount 4 9 (2 * n + 1) : ℤ)) =
      𝔣 2 ^ 3 * 𝔣 3 * invOfUnit (𝔣 1 ^ 3 * 𝔣 6) 1 := by
  have hc : constantCoeff (𝔣 1 ^ 3 * 𝔣 6) = (1 : ℤ) := by
    rw [map_mul, map_pow, constantCoeff_qEulerProduct (by decide),
      constantCoeff_qEulerProduct (by decide)]
    rfl
  rw [← regularPartitionCount_four_nine_odd_generatingFunction]
  rw [mul_assoc, mul_comm (mk _), ← mul_assoc, mul_invOfUnit _ _ hc, one_mul]

example :
    (regularPartitionCount 4 9 9 : ℤ) - 3 * regularPartitionCount 4 9 7 +
      5 * regularPartitionCount 4 9 3 = 0 := by
  have hp4 : coeff 4 (pentagonalSeries ℤ) = 0 := by
    apply coeff_pentagonalSeries_eq_zero
    rintro ⟨j, hj⟩
    have h := two_mul_natCast_pentagonal j
    rw [hj] at h
    norm_num at h
    exact (by norm_num : ¬ IsSquare (97 : ℤ)) ⟨6 * j - 1, by nlinarith only [h]⟩
  have hd0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  have hd1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have hd2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have hd3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  have hd4 : Finset.antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by decide
  have hp0 : constantCoeff (pentagonalSeries ℤ) = 1 := by
    rw [← qEulerProduct_one]
    exact constantCoeff_qEulerProduct (by decide)
  have hc (n : ℕ) (hn : n ≤ 4) :
      coeff n (𝔣 1 ^ 3) = if n = 0 then 1 else if n = 1 then -3 else if n = 3 then 5 else 0 := by
    rw [qEulerProduct_one]
    interval_cases n <;>
      norm_num [pow_succ, coeff_mul, hd0, hd1, hd2, hd3, hd4,
        coeff_pentagonalSeries_one, coeff_pentagonalSeries_two,
        coeff_pentagonalSeries_three, hp4, hp0]
  have hz (d k : ℕ) (hd : 0 < d) (hdk : d < k) : coeff d (𝔣 k) = 0 := by
    rw [qEulerProduct_eq_expand k (by omega),
      coeff_expand_of_not_dvd _ _ _ (Nat.not_dvd_of_pos_of_lt hd hdk)]
  have hden (n : ℕ) (hn : n ≤ 4) : coeff n (𝔣 1 ^ 3 * 𝔣 6) = coeff n (𝔣 1 ^ 3) := by
    interval_cases n <;>
      norm_num [coeff_mul, hd0, hd1, hd2, hd3, hd4, hc, hz,
        coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct]
  have hnum : coeff 4 (𝔣 2 ^ 3 * 𝔣 3) = 0 := by
    have h34 : coeff 4 (𝔣 3) = 0 := by
      rw [qEulerProduct_eq_expand 3 (by decide), coeff_expand_of_not_dvd _ _ _ (by decide)]
    have h2 (n : ℕ) (hn : n ≤ 4) :
        coeff n (𝔣 2 ^ 3) = if n = 0 then 1 else if n = 2 then -3 else 0 := by
      rw [← expand_qEulerProduct 2 1 two_ne_zero one_ne_zero, ← map_pow]
      interval_cases n <;> simp only [coeff_expand] <;> norm_num [hc,
        coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct]
    norm_num [coeff_mul, hd4, h2, hz, h34, coeff_zero_eq_constantCoeff,
      constantCoeff_qEulerProduct]
  have h := congrArg (coeff 4) regularPartitionCount_four_nine_odd_generatingFunction
  rw [hnum, coeff_mul] at h
  rw [hd4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
  simp only [hden 0 (by decide), hden 1 (by decide), hden 2 (by decide),
    hden 3 (by decide), hden 4 (by decide), hc 0 (by decide), hc 1 (by decide),
    hc 2 (by decide), hc 3 (by decide), hc 4 (by decide), coeff_mk] at h
  change (1 : ℤ) * regularPartitionCount 4 9 9 +
    (-3 * regularPartitionCount 4 9 7 + (0 * regularPartitionCount 4 9 5 +
      (5 * regularPartitionCount 4 9 3 + 0 * regularPartitionCount 4 9 1))) = 0 at h
  linear_combination h

end RegularPartitionsLKRegularPartitionCountFourNineOddGeneratingFunction
end MathlibExtTest.Combinatorics.Enumerative.Partition
