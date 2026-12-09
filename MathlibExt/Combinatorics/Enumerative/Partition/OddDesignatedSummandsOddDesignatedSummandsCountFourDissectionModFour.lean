/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsModFour

/-!
# Four-dissection congruences for odd designated-summand partitions

The coefficients counting odd designated-summand partitions at indices `4n` and `4n+2`
satisfy the two Euler-product congruences modulo four. The proof uses the internal
congruence, the exact two-dissection, and coefficient extraction from the squared series.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 6.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" => qEulerProduct

private theorem even_subseries_eq_square :
    PowerSeries.mk (fun k => oddDesignatedSummandsCount (2 * k)) =
      PowerSeries.mk oddDesignatedSummandsCount ^ 2 := by
  have hunit : IsUnit (𝔣 1 ^ 2 * 𝔣 3 ^ 2 * 𝔣 12 ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp (disch := decide) [constantCoeff_qEulerProduct]
  apply hunit.mul_left_cancel
  have h := congrArg (fun F : ℤ⟦X⟧ => F ^ 2)
    oddDesignatedSummandsCount_generatingFunction
  simp only [mul_pow, ← pow_mul, Nat.reduceMul] at h
  exact oddDesignatedSummandsCount_two_dissection.1.trans h.symm

local notation "S₄" => (ZMod 4)⟦X⟧
local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 4))
local notation "𝔉" k:arg => red (𝔣 k)
local notation "G" => red (PowerSeries.mk oddDesignatedSummandsCount)
local notation "E" => red (PowerSeries.mk (fun k => oddDesignatedSummandsCount (2 * k)))
local notation "σ" => expand 2 two_ne_zero (R := ZMod 4)

private theorem twice_euler_power (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    (2 : S₄) * 𝔉 k ^ (2 * m) = 2 * 𝔉 (2 * k) ^ m := by
  ext n
  have h : (2 : ℤ) * coeff n (𝔣 k ^ (2 * m)) ≡
      2 * coeff n (𝔣 (2 * k) ^ m) [ZMOD 4] := by
    simpa [mul_comm k] using
      (qEulerProduct_iterated_primePower_congruence 2 1 k 1 m
        Nat.prime_two hk (by decide) hm (by decide) n).mul_left' (c := 2)
  simpa only [coeff_ofNat_mul, ← map_pow, coeff_map, Int.coe_castRingHom,
    Int.cast_mul, Int.cast_ofNat] using (ZMod.intCast_eq_intCast_iff _ _ 4).mpr h

/-- **$PD_2(4n)$ and $PD_2(4n+2)$ modulo 4.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ in the ring
of integer power series in $q$, and let $PD_2(n)$ be the number of partitions of $n$ with
designated summands in which every part is odd. For every $n \ge 0$, the coefficient of $q^n$ in
$f_6^2 \sum_{k \ge 0} PD_2(4k) q^k$ is congruent modulo $4$ to the coefficient of $q^n$ in
$f_2^6 + q f_6^2 f_{12}^2$, and $PD_2(4n + 2)$ is congruent modulo $4$ to the coefficient of
$q^n$ in $2 f_2^3 f_6$.

Since $f_6$ is invertible, this says $\sum_{n \ge 0} PD_2(4n) q^n \equiv f_2^6 / f_6^2 + q f_{12}^2$
(the source's eq. (3)) and $\sum_{n \ge 0} PD_2(4n + 2) q^n \equiv 2 f_2^3 f_6$ coefficientwise
modulo $4$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 6
(`integers-2024-A16-thm-6`). -/
public theorem oddDesignatedSummandsCount_four_dissection_mod_four (n : ℕ) :
    coeff n (𝔣 6 ^ 2 * PowerSeries.mk (fun k => oddDesignatedSummandsCount (4 * k))) ≡
      coeff n (𝔣 2 ^ 6 + X * 𝔣 6 ^ 2 * 𝔣 12 ^ 2) [ZMOD 4] ∧
    oddDesignatedSummandsCount (4 * n + 2) ≡ coeff n (2 * 𝔣 2 ^ 3 * 𝔣 6) [ZMOD 4]
    := by
  constructor
  · have hG : red (PowerSeries.mk (fun k => oddDesignatedSummandsCount (4 * k))) = G := by
      ext k
      simp only [coeff_map, coeff_mk, Int.coe_castRingHom]
      exact (ZMod.intCast_eq_intCast_iff _ _ 4).mpr
        (oddDesignatedSummandsCount_four_mul_mod_four k)
    have h : red (𝔣 6 ^ 2 * PowerSeries.mk (fun k => oddDesignatedSummandsCount (4 * k))) =
        red (𝔣 2 ^ 6 + X * 𝔣 6 ^ 2 * 𝔣 12 ^ 2) := by
      simpa only [map_mul, map_pow, map_add, map_X, hG] using
        oddDesignatedSummandsCount_generatingFunction_mod_four
    apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
    simpa only [coeff_map, Int.coe_castRingHom] using congrArg (coeff n) h
  · have hexpand (k : ℕ) (hk : k ≠ 0) : σ (𝔉 k) = 𝔉 (2 * k) := by
      rw [← map_expand, expand_qEulerProduct 2 k two_ne_zero hk]
    have hunit : IsUnit (𝔉 1 ^ 2 * 𝔉 12 ^ 2) := by
      rw [← map_pow, ← map_pow, ← map_mul]
      apply IsUnit.map red
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp (disch := decide) [constantCoeff_qEulerProduct]
    have hunitSix : IsUnit (𝔉 6 ^ 2) := by
      rw [← map_pow]
      apply IsUnit.map red
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp (disch := decide) [constantCoeff_qEulerProduct]
    have h₁₈ : 𝔉 1 ^ 8 = 𝔉 4 ^ 2 :=
      (map_qEulerProduct_pow_mul_four_zmod_four 1 2 (by decide)).trans
        (map_qEulerProduct_pow_mul_four_zmod_four 2 1 (by decide))
    have h₆ : 𝔉 6 ^ 4 = 𝔉 12 ^ 2 :=
      map_qEulerProduct_pow_mul_four_zmod_four 6 1 (by decide)
    have hClear : 𝔉 3 ^ 2 * E = 𝔉 1 ^ 6 := by
      have h := congrArg red oddDesignatedSummandsCount_two_dissection.1
      simp only [map_mul, map_pow] at h
      apply hunit.mul_right_cancel
      calc
        (𝔉 3 ^ 2 * E) * (𝔉 1 ^ 2 * 𝔉 12 ^ 2) = 𝔉 4 ^ 2 * 𝔉 6 ^ 4 := by
          linear_combination h
        _ = 𝔉 1 ^ 6 * (𝔉 1 ^ 2 * 𝔉 12 ^ 2) := by
          rw [← h₁₈, h₆]
          ring
    have hSplit : G = σ E + X * σ (𝔉 6 ^ 2) := by
      have h := congrArg σ hClear
      simp (disch := decide) only [map_mul, map_pow, hexpand, Nat.reduceMul] at h
      apply hunitSix.mul_left_cancel
      rw [oddDesignatedSummandsCount_generatingFunction_mod_four, mul_add, h]
      simp (disch := decide) only [map_pow, hexpand, Nat.reduceMul]
      ring
    have hE : E = G ^ 2 := by
      simpa only [map_pow] using congrArg red even_subseries_eq_square
    have hSquare : G ^ 2 =
        σ (E ^ 2 + X * 𝔉 12 ^ 2) + X * σ (2 * E * 𝔉 6 ^ 2) := by
      rw [hSplit]
      simp (disch := decide) only [map_add, map_mul, map_pow, map_ofNat, expand_X,
        hexpand, Nat.reduceMul]
      rw [← map_qEulerProduct_pow_mul_four_zmod_four 12 1 (by decide)]
      ring
    have hTwice : 2 * E * 𝔉 6 ^ 2 = 2 * 𝔉 2 ^ 3 * 𝔉 6 := by
      have h := congrArg (fun F : S₄ => 2 * F) hClear
      have h₁ := twice_euler_power 1 3 (by decide) (by decide)
      have h₃ := twice_euler_power 3 1 (by decide) (by decide)
      linear_combination 𝔉 6 * h - E * 𝔉 6 * h₃ + 𝔉 6 * h₁
    have hcoeff : coeff (2 * n + 1) E = coeff n (2 * 𝔉 2 ^ 3 * 𝔉 6) := by
      rw [hE, hSquare, map_add, coeff_expand_of_not_dvd _ _ _ (by omega),
        zero_add, coeff_succ_X_mul, coeff_expand_mul, hTwice]
    apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
    simpa only [← map_mul, ← map_pow, ← map_ofNat red, coeff_map, coeff_mk,
      Int.coe_castRingHom, show 2 * (2 * n + 1) = 4 * n + 2 by omega] using hcoeff

end

end MetaMathlibExt
