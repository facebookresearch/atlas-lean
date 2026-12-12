/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence

/-!
# Divisibility by four of odd designated-summand partitions of `48n + 26`

The even and odd generating-function dissections reduce the coefficient at `48n + 26`
to a doubled square. Reduction modulo two identifies that square with an expanded series;
the congruence for arguments `6n + 3` then gives the required vanishing.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for
2-Regular Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 14.
-/

open PowerSeries

namespace MetaMathlibExt

local notation "S₄" => (ZMod 4)⟦X⟧
local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 4))
local notation "𝔉" k:arg => red (qEulerProduct k)
local notation "G" => red (PowerSeries.mk oddDesignatedSummandsCount)
local notation "σ" => expand 2 two_ne_zero (R := ZMod 4)

private theorem even_series_eq_square :
    PowerSeries.mk (fun n => oddDesignatedSummandsCount (2 * n)) =
      PowerSeries.mk oddDesignatedSummandsCount ^ 2 := by
  have hu : IsUnit (qEulerProduct 1 ^ 2 * qEulerProduct 3 ^ 2 *
      qEulerProduct 12 ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp (disch := decide) [constantCoeff_qEulerProduct]
  apply hu.mul_left_cancel
  rw [oddDesignatedSummandsCount_two_dissection.1]
  have hg := congrArg (fun F : ℤ⟦X⟧ => F ^ 2)
    oddDesignatedSummandsCount_generatingFunction
  simpa only [mul_pow, ← pow_mul, Nat.reduceMul] using hg.symm

private theorem odd_series_mod_four :
    red (PowerSeries.mk (fun n => oddDesignatedSummandsCount (2 * n + 1))) = 𝔉 6 ^ 2 := by
  have hg := congrArg red oddDesignatedSummandsCount_two_dissection.2
  simp only [map_mul, map_pow] at hg
  have h₁ := map_qEulerProduct_pow_mul_four_zmod_four 1 1 (by decide)
  have h₂ := map_qEulerProduct_pow_mul_four_zmod_four 2 1 (by decide)
  have h₆ := map_qEulerProduct_pow_mul_four_zmod_four 6 1 (by decide)
  simp only [Nat.reduceMul] at h₁ h₂ h₆
  rw [h₁, ← h₂, ← h₆] at hg
  have hu : IsUnit (𝔉 2 ^ 2 * 𝔉 2 ^ 4 * 𝔉 6 ^ 2) := by
    have h : IsUnit (qEulerProduct 2 ^ 2 * qEulerProduct 2 ^ 4 *
        qEulerProduct 6 ^ 2) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp (disch := decide) [constantCoeff_qEulerProduct]
    simpa only [map_mul, map_pow] using h.map red
  apply hu.mul_left_cancel
  linear_combination hg

private theorem counting_series_split : G = σ (G ^ 2) + X * σ (𝔉 6 ^ 2) := by
  have hSplit : PowerSeries.mk oddDesignatedSummandsCount =
      expand 2 two_ne_zero (PowerSeries.mk (fun n => oddDesignatedSummandsCount (2 * n))) +
        X * expand 2 two_ne_zero
          (PowerSeries.mk (fun n => oddDesignatedSummandsCount (2 * n + 1))) := by
    ext n
    simp only [map_add]
    by_cases hn : 2 ∣ n
    · obtain ⟨j, rfl⟩ := hn
      rw [coeff_expand_mul, ← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul']
      split_ifs with hj
      · rw [coeff_expand_of_not_dvd _ _ _ (by omega)]
        simp
      · simp
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
      rw [coeff_expand_of_not_dvd _ _ _ (by omega), coeff_succ_X_mul,
        coeff_expand_mul]
      simp
  have h := congrArg red hSplit
  simpa only [map_add, map_mul, map_X, map_expand, even_series_eq_square, map_pow,
    odd_series_mod_four] using h

private theorem twice_square (U : S₄) : 2 * U ^ 2 = σ (2 * U) := by
  let r : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) (ZMod 2)
  have h : PowerSeries.map r (U ^ 2) = PowerSeries.map r (σ U) := by
    rw [map_pow, map_expand]
    simpa only [ZMod.card] using (FiniteField.PowerSeries.expand_card
      (PowerSeries.map r U)).symm
  have hs : ∀ a b : ZMod 4, r a = r b → 2 * a = 2 * b := by decide
  simp only [map_mul, map_ofNat]
  ext n
  simp only [coeff_ofNat_mul]
  exact hs _ _ (by simpa only [coeff_map] using congrArg (coeff n) h)

private theorem coeff_even_split (U V : S₄) (n : ℕ) :
    coeff (2 * n) (σ U + X * σ V) = coeff n U := by
  rw [map_add, coeff_expand_mul, ← pow_one (X : S₄), coeff_X_pow_mul']
  split_ifs with hn
  · rw [coeff_expand_of_not_dvd _ _ _ (by omega), add_zero]
  · exact add_zero _

private theorem coeff_odd_split (U V : S₄) (n : ℕ) :
    coeff (2 * n + 1) (σ U + X * σ V) = coeff n V := by
  rw [map_add, coeff_expand_of_not_dvd _ _ _ (by omega), coeff_succ_X_mul,
    coeff_expand_mul, zero_add]

private theorem coeff_six_mul_add_three (n : ℕ) : coeff (6 * n + 3) (G * 𝔉 6) = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  have hij' : i + j = 6 * n + 3 := Finset.mem_antidiagonal.mp hij
  by_cases hj : 6 ∣ j
  · obtain ⟨k, rfl⟩ := hj
    have hi : i = 6 * (n - k) + 3 := by omega
    rw [hi, coeff_map, coeff_mk]
    have h := (oddDesignatedSummandsCount_odd_args_mod_four (n - k)).2.1
    have hc := (ZMod.intCast_eq_intCast_iff _ _ 4).mpr h
    simp only [Int.coe_castRingHom, Int.cast_zero, hc, zero_mul]
  · have hzero : coeff j (𝔉 6) = 0 := by
      rw [qEulerProduct_eq_expand 6 (by decide), map_expand,
        coeff_expand_of_not_dvd _ _ _ hj]
    rw [hzero, mul_zero]

/-- **$PD_2(48n+26)$ is divisible by 4.** Let $PD_2(n)$ be the number of partitions of $n$ with
designated summands in which every part is odd. For every $n \ge 0$,
$PD_2(48n + 26) \equiv 0 \pmod 4$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 14
(`integers-2024-A16-thm-14`). -/
public theorem oddDesignatedSummandsCount_fortyEight_mul_add_twentySix (n : ℕ) :
    oddDesignatedSummandsCount (48 * n + 26) ≡ 0 [ZMOD 4] := by
  have hSquare : G ^ 2 = σ (G ^ 4 + X * 𝔉 6 ^ 4) +
      X * σ (2 * (G ^ 2 * 𝔉 6 ^ 2)) := by
    calc
      G ^ 2 = (σ (G ^ 2) + X * σ (𝔉 6 ^ 2)) ^ 2 :=
        congrArg (· ^ 2) counting_series_split
      _ = _ := by
        simp only [map_add, map_mul, map_pow, expand_X, map_ofNat]
        ring
  have hcoeff : coeff (48 * n + 26) G = 0 := by
    calc
      _ = coeff (24 * n + 13) (G ^ 2) := by
        rw [show 48 * n + 26 = 2 * (24 * n + 13) by omega]
        exact (congrArg (coeff (2 * (24 * n + 13))) counting_series_split).trans
          (coeff_even_split _ _ _)
      _ = coeff (12 * n + 6) (2 * (G ^ 2 * 𝔉 6 ^ 2)) := by
        rw [show 24 * n + 13 = 2 * (12 * n + 6) + 1 by omega]
        exact (congrArg (coeff (2 * (12 * n + 6) + 1)) hSquare).trans
          (coeff_odd_split _ _ _)
      _ = coeff (6 * n + 3) (2 * (G * 𝔉 6)) := by
        rw [← mul_pow, twice_square, show 12 * n + 6 = 2 * (6 * n + 3) by omega,
          coeff_expand_mul]
      _ = 0 := by rw [coeff_ofNat_mul, coeff_six_mul_add_three, mul_zero]
  apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
  simpa only [coeff_map, Int.coe_castRingHom, coeff_mk, Int.cast_zero] using hcoeff

end MetaMathlibExt
