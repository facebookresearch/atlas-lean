/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsModFour

/-!
# Divisibility of odd designated-summand partition counts at `8n + 6`

The reduced generating function splits into its expanded square and an odd term
supported at degrees congruent to one modulo four. Squaring this identity and using
characteristic four shows that the counts at `8n + 6` vanish modulo four.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Corollary 2
(`integers-2024-A16-cor-2`).
-/

open PowerSeries

namespace MetaMathlibExt

local notation "S₄" => (ZMod 4)⟦X⟧
local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 4))
local notation "𝔉" k:arg => red (qEulerProduct k)
local notation "G" => red (PowerSeries.mk oddDesignatedSummandsCount)
local notation "σ" => expand 2 two_ne_zero (R := ZMod 4)

private theorem coeff_vanish_of_split (P V : S₄)
    (h : P = σ (P ^ 2) + X * σ (σ V)) (n : ℕ) :
    coeff (8 * n + 6) P = 0 := by
  let A := P ^ 4 + X * σ (V ^ 2)
  have hfour : (4 : S₄) = 0 := by
    rw [← map_ofNat (C (R := ZMod 4)) 4]
    change C (0 : ZMod 4) = 0
    exact map_zero C
  have hsquare : P ^ 2 = σ A + X * σ (2 * (P ^ 2 * σ V)) := by
    calc
      P ^ 2 = (σ (P ^ 2) + X * σ (σ V)) ^ 2 := congrArg (· ^ 2) h
      _ = _ := by
        dsimp only [A]
        simp only [map_add, map_mul, map_pow, expand_X, map_ofNat]
        ring
  have htwice : 2 * P ^ 2 = σ (2 * A) := by
    rw [hsquare]
    simp only [map_mul, map_ofNat]
    linear_combination (X * σ (P ^ 2) * σ (σ V)) * hfour
  have hfinal : P ^ 2 = σ A + X * σ (σ (2 * A * V)) := by
    rw [hsquare, ← mul_assoc (2 : S₄) (P ^ 2) (σ V), htwice, ← map_mul]
  have hc : coeff (4 * n + 3) (P ^ 2) = 0 := by
    rw [hfinal, map_add, coeff_expand_of_not_dvd _ _ _ (by omega), zero_add,
      show 4 * n + 3 = 2 * (2 * n + 1) + 1 by omega, coeff_succ_X_mul,
      coeff_expand_mul, coeff_expand_of_not_dvd _ _ _ (by omega)]
  rw [h, show 8 * n + 6 = 2 * (4 * n + 3) by omega, map_add, coeff_expand_mul,
    hc, zero_add, show 2 * (4 * n + 3) = (8 * n + 5) + 1 by omega,
    coeff_succ_X_mul, coeff_expand_of_not_dvd _ _ _ (by omega)]

/-- **$PD_2(8n+6)$ is divisible by 4.** Let $PD_2(n)$ be the number of partitions of $n$ with
designated summands in which every part is odd. For every $n \ge 0$,
$PD_2(8n + 6) \equiv 0 \pmod 4$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Corollary 2
(`integers-2024-A16-cor-2`). -/
public theorem oddDesignatedSummandsCount_eight_mul_add_six (n : ℕ) :
    oddDesignatedSummandsCount (8 * n + 6) ≡ 0 [ZMOD 4] := by
  let D := 𝔉 2 ^ 2 * 𝔉 24 ^ 2
  have h₂ : 𝔉 2 ^ 8 = 𝔉 8 ^ 2 :=
    (map_qEulerProduct_pow_mul_four_zmod_four 2 2 (by decide)).trans
      (map_qEulerProduct_pow_mul_four_zmod_four 4 1 (by decide))
  have hD : IsUnit D := by
    have hu : IsUnit (qEulerProduct 2 ^ 2 * qEulerProduct 24 ^ 2) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp [constantCoeff_qEulerProduct (by decide : 1 ≤ 2),
        constantCoeff_qEulerProduct (by decide : 1 ≤ 24)]
    simpa only [D, map_mul, map_pow] using hu.map red
  have hscale : 𝔉 6 ^ 2 * σ (G ^ 2) = 𝔉 2 ^ 6 := by
    apply hD.mul_left_cancel
    have hh := congrArg (fun U : ℤ⟦X⟧ => σ ((red U) ^ 2))
      oddDesignatedSummandsCount_generatingFunction
    simp (disch := decide) only [map_mul, map_pow, ← map_expand,
      expand_qEulerProduct, Nat.reduceMul] at hh
    simp only [mul_pow, ← pow_mul, Nat.reduceMul, map_expand] at hh
    rw [← map_pow σ G 2] at hh
    rw [map_qEulerProduct_pow_mul_four_zmod_four 12 1 (by decide), ← h₂] at hh
    dsimp only [D]
    linear_combination hh
  have hSix : IsUnit (𝔉 6 ^ 2) := by
    apply IsUnit.pow
    apply IsUnit.map red
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qEulerProduct (by decide : 1 ≤ 6)]
    exact isUnit_one
  have hV : σ (σ (𝔉 3 ^ 2)) = 𝔉 12 ^ 2 := by
    simp (disch := decide) only [map_pow, ← map_expand, expand_qEulerProduct, Nat.reduceMul]
  have hsplit : G = σ (G ^ 2) + X * σ (σ (𝔉 3 ^ 2)) := by
    apply hSix.mul_left_cancel
    rw [oddDesignatedSummandsCount_generatingFunction_mod_four, mul_add, hscale, hV]
    ring
  apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
  have hc := coeff_vanish_of_split G (𝔉 3 ^ 2) hsplit n
  simpa only [coeff_map, Int.coe_castRingHom, coeff_mk, Int.cast_zero] using hc

end MetaMathlibExt
