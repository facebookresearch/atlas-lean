/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct

/-!
# The internal congruence modulo four for odd designated-summand partitions

The reciprocal Euler-product dissection simplifies the generating function modulo four.
Its even subseries equals the square of the original series. Taking even coefficients
of that square recovers the original series, giving `PD₂(4n) ≡ PD₂(n) (mod 4)` for all `n`.

## References

* James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
  Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, pp. 1–17,
  Lemma 3 (p. 3) and Theorem 7 (p. 9).
* Daniel Herden, Mark R. Sepanski, Jonathan Stanfill, Cordell C. Hammon, Joel Henningsen,
  Henry Ickes, and Indalecio Ruiz, *Partitions with Designated Summands Not Divisible by
  $2^\ell$, 2, and $3^\ell$ Modulo 2, 4, and 3*, INTEGERS 23 (2023), Article A43, pp. 1–23,
  Lemma 4 (p. 13).
* M. D. Hirschhorn, *The Power of q, a Personal Journey*, Developments in Mathematics 49,
  Springer (2017), Equation (30.12.3), the reciprocal dissection used here as
  `one_div_f1_f3_two_dissection` from `SignedEulerProduct`.
-/

open PowerSeries

namespace MetaMathlibExt

local notation "S₄" => (ZMod 4)⟦X⟧
local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 4))
local notation "𝔉" k:arg => red (qEulerProduct k)
local notation "G" => red (PowerSeries.mk oddDesignatedSummandsCount)
local notation "σ" => expand 2 two_ne_zero (R := ZMod 4)

private theorem euler_pow_mul_four_mod_four (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    𝔉 k ^ (4 * m) = 𝔉 (2 * k) ^ (2 * m) := by
  ext n
  simp only [← map_pow, coeff_map, Int.coe_castRingHom]
  apply (ZMod.intCast_eq_intCast_iff _ _ 4).mpr
  simpa [mul_comm k] using qEulerProduct_iterated_primePower_congruence 2 2 k 1 m
    Nat.prime_two hk (by decide) hm (by decide) n

private theorem constantCoeff_euler_mod_four {k : ℕ} (hk : 0 < k) :
    constantCoeff (𝔉 k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
    constantCoeff_qEulerProduct hk, map_one]

/-- **The generating function for odd designated-summand partitions modulo four.** In
power series over $\mathbb Z/4\mathbb Z$, multiplying the series of counts by $f_6^2$ gives
$f_2^6 + q f_6^2 f_{12}^2$, where $f_k$ denotes the reduced Euler product. This is the
cleared form of Herden et al., Lemma 4. -/
public theorem oddDesignatedSummandsCount_generatingFunction_mod_four :
    𝔉 6 ^ 2 * G = 𝔉 2 ^ 6 + X * 𝔉 6 ^ 2 * 𝔉 12 ^ 2 := by
  have hg := congrArg red oddDesignatedSummandsCount_generatingFunction
  have hr := congrArg red one_div_f1_f3_two_dissection
  simp only [map_mul, map_pow, map_add, map_X] at hg hr
  let P := 𝔉 2 ^ 4 * 𝔉 8 ^ 2 * 𝔉 12 ^ 2 * 𝔉 24 ^ 2
  have h₂ : 𝔉 2 ^ 4 = 𝔉 4 ^ 2 := euler_pow_mul_four_mod_four 2 1 (by decide) (by decide)
  have h₄ : 𝔉 4 ^ 4 = 𝔉 8 ^ 2 := euler_pow_mul_four_mod_four 4 1 (by decide) (by decide)
  have h₁₂ : 𝔉 12 ^ 4 = 𝔉 24 ^ 2 := euler_pow_mul_four_mod_four 12 1 (by decide) (by decide)
  have h₂₈ : 𝔉 2 ^ 8 = 𝔉 8 ^ 2 :=
    (euler_pow_mul_four_mod_four 2 2 (by decide) (by decide)).trans h₄
  have he : 𝔉 2 ^ 2 * 𝔉 8 ^ 4 * 𝔉 12 ^ 6 = P * 𝔉 2 ^ 6 := by
    dsimp only [P]
    rw [show 𝔉 8 ^ 4 = (𝔉 8 ^ 2) ^ 2 by ring, ← h₂₈, ← h₁₂]
    ring
  have ho : 𝔉 4 ^ 6 * 𝔉 6 ^ 2 * 𝔉 24 ^ 4 = P * (𝔉 6 ^ 2 * 𝔉 12 ^ 2) := by
    dsimp only [P]
    rw [show 𝔉 24 ^ 4 = (𝔉 24 ^ 2) ^ 2 by ring, h₂, ← h₄, ← h₁₂]
    ring
  have hscaled : P * (𝔉 6 ^ 2 * G) =
      𝔉 2 ^ 2 * 𝔉 8 ^ 4 * 𝔉 12 ^ 6 + X * (𝔉 4 ^ 6 * 𝔉 6 ^ 2 * 𝔉 24 ^ 4) := by
    have hcancel : IsUnit (𝔉 4 * 𝔉 6 ^ 2) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp (disch := decide) [constantCoeff_euler_mod_four]
    apply hcancel.mul_right_cancel
    dsimp only [P]
    linear_combination (𝔉 12 * G) * hr +
      (𝔉 2 ^ 2 * 𝔉 8 ^ 4 * 𝔉 12 ^ 6 + X * 𝔉 4 ^ 6 * 𝔉 6 ^ 2 * 𝔉 24 ^ 4) * hg
  have hP : IsUnit P := by
    dsimp only [P]
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp (disch := decide) [constantCoeff_euler_mod_four]
  apply hP.mul_left_cancel
  rw [hscaled, he, ho]
  ring

/-- **The internal congruence $PD_2(4n) \equiv PD_2(n) \pmod 4$.** Let $PD_2(n)$ be the number of
partitions of $n$ with designated summands in which every part is odd. For every $n \ge 0$,
$PD_2(4n) \equiv PD_2(n) \pmod 4$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 7
(`integers-2024-A16-thm-7`). -/
public theorem oddDesignatedSummandsCount_four_mul_mod_four (n : ℕ) :
    oddDesignatedSummandsCount (4 * n) ≡ oddDesignatedSummandsCount n [ZMOD 4] := by
  have hexpand (k : ℕ) : σ (𝔉 (k + 1)) = 𝔉 (2 * (k + 1)) := by
    rw [← map_expand, qEulerProduct_eq_expand (k + 1) (by omega),
      qEulerProduct_eq_expand (2 * (k + 1)) (by omega), expand_mul]
  have h₃ : 𝔉 3 ^ 4 = 𝔉 6 ^ 2 := euler_pow_mul_four_mod_four 3 1 (by decide) (by decide)
  have h₆ : 𝔉 6 ^ 4 = 𝔉 12 ^ 2 := euler_pow_mul_four_mod_four 6 1 (by decide) (by decide)
  have h₁₈ : 𝔉 1 ^ 8 = 𝔉 4 ^ 2 :=
    (euler_pow_mul_four_mod_four 1 2 (by decide) (by decide)).trans
      (euler_pow_mul_four_mod_four 2 1 (by decide) (by decide))
  -- The square of the integral generating-function equation, reduced modulo four.
  have hg := congrArg (fun F => (red F) ^ 2) oddDesignatedSummandsCount_generatingFunction
  simp only [map_mul, map_pow, mul_pow] at hg
  have hEven : 𝔉 3 ^ 2 * G ^ 2 = 𝔉 1 ^ 6 := by
    have hc : IsUnit (𝔉 1 ^ 2 * 𝔉 12 ^ 2) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp (disch := decide) [constantCoeff_euler_mod_four]
    apply hc.mul_right_cancel
    have hr : 𝔉 1 ^ 6 * (𝔉 1 ^ 2 * 𝔉 12 ^ 2) = 𝔉 4 ^ 2 * 𝔉 12 ^ 2 := by
      rw [← h₁₈]
      ring
    rw [hr, ← h₆]
    rw [← h₆] at hg
    linear_combination hg
  have hFourth : 𝔉 6 ^ 2 * G ^ 4 = 𝔉 2 ^ 6 := by
    have hh := congrArg (fun F : S₄ => F ^ 2) hEven
    simp only [mul_pow, ← pow_mul, Nat.reduceMul, h₃] at hh
    exact hh.trans (euler_pow_mul_four_mod_four 1 3 (by decide) (by decide))
  have hunitSix : IsUnit (𝔉 6 ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp (disch := decide) [constantCoeff_euler_mod_four]
  have hOriginal : G = G ^ 4 + X * 𝔉 12 ^ 2 := by
    apply hunitSix.mul_left_cancel
    rw [oddDesignatedSummandsCount_generatingFunction_mod_four, mul_add, hFourth]
    ring
  have hSplit : G = σ (G ^ 2) + X * σ (𝔉 6 ^ 2) := by
    have hh := congrArg σ hEven
    simp only [map_mul, map_pow, hexpand, Nat.reduceAdd, Nat.reduceMul] at hh ⊢
    apply hunitSix.mul_left_cancel
    rw [oddDesignatedSummandsCount_generatingFunction_mod_four, mul_add, hh]
    ring
  have coeffEven (U V : S₄) (j : ℕ) : coeff (2 * j) (σ U + X * σ V) = coeff j U := by
    rw [map_add, coeff_expand_mul, ← pow_one (X : S₄), coeff_X_pow_mul']
    split_ifs with hj
    · rw [coeff_expand_of_not_dvd _ _ _ (by omega), add_zero]
    · exact add_zero _
  have hSquare : G ^ 2 = σ (G ^ 4 + X * 𝔉 12 ^ 2) + X * σ (2 * (G ^ 2 * 𝔉 6 ^ 2)) := by
    calc
      G ^ 2 = (σ (G ^ 2) + X * σ (𝔉 6 ^ 2)) ^ 2 := congrArg (· ^ 2) hSplit
      _ = _ := by
        simp only [map_add, map_mul, map_pow, expand_X, map_ofNat, hexpand,
          Nat.reduceAdd, Nat.reduceMul]
        rw [← euler_pow_mul_four_mod_four 12 1 (by decide) (by decide)]
        ring
  have hcoeff : coeff (4 * n) G = coeff n G := calc
    _ = coeff (2 * n) (G ^ 2) := by
      rw [show 4 * n = 2 * (2 * n) by omega]
      exact (congrArg (coeff (2 * (2 * n))) hSplit).trans (coeffEven _ _ _)
    _ = coeff n (G ^ 4 + X * 𝔉 12 ^ 2) := by
      simpa only [coeffEven] using congrArg (coeff (2 * n)) hSquare
    _ = _ := congrArg (coeff n) hOriginal.symm
  apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
  simpa only [coeff_map, Int.coe_castRingHom, coeff_mk] using hcoeff

end MetaMathlibExt
