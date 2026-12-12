/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
import Mathlib.Tactic.Ring

/-!
# The 2-dissection of odd designated-summand partition counts modulo four

Reducing the integral 2-dissection modulo four and cancelling unit Euler factors gives
the coefficientwise congruences for the even and odd subseries.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 5.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" => qEulerProduct
local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 4))
local notation "𝔉" k:arg => red (𝔣 k)

/-- **The 2-dissection of $\mathrm{PD}_2$ modulo 4.** Write $\mathrm{PD}_2(m)$ for the number of
partitions of $m$ with designated summands in which every part is odd, and write
$f_k = \prod_{j \ge 1} (1 - q^{kj})$ for the Euler product, an integer power series in $q$. For
every natural number $n$, the $n$th coefficient of
$f_1^2 f_3^2 \sum_{k \ge 0} \mathrm{PD}_2(2k) q^k$ is congruent modulo $4$ to the $n$th coefficient
of $f_4^2$, and $\mathrm{PD}_2(2n + 1)$ is congruent modulo $4$ to the $n$th coefficient of $f_6^2$.

Coefficientwise, these are $\sum_{k} \mathrm{PD}_2(2k) q^k \equiv f_4^2 / (f_1^2 f_3^2) \pmod 4$,
with its denominator cleared, and $\sum_{k} \mathrm{PD}_2(2k + 1) q^k \equiv f_6^2 \pmod 4$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 5
(`integers-2024-A16-thm-5`). -/
public theorem oddDesignatedSummandsCount_two_dissection_mod_four (n : ℕ) :
    coeff n (𝔣 1 ^ 2 * 𝔣 3 ^ 2 *
        PowerSeries.mk (fun k => oddDesignatedSummandsCount (2 * k))) ≡
      coeff n (𝔣 4 ^ 2) [ZMOD 4] ∧
    oddDesignatedSummandsCount (2 * n + 1) ≡ coeff n (𝔣 6 ^ 2) [ZMOD 4] := by
  have hunit (k : ℕ) (hk : 0 < k) : IsUnit (𝔉 k) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff,
      coeff_map, coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct hk, map_one]
    exact isUnit_one
  have h₁ : 𝔉 1 ^ 4 = 𝔉 2 ^ 2 :=
    map_qEulerProduct_pow_mul_four_zmod_four 1 1 (by decide)
  have h₂ : 𝔉 2 ^ 4 = 𝔉 4 ^ 2 :=
    map_qEulerProduct_pow_mul_four_zmod_four 2 1 (by decide)
  have h₆ : 𝔉 6 ^ 4 = 𝔉 12 ^ 2 :=
    map_qEulerProduct_pow_mul_four_zmod_four 6 1 (by decide)
  obtain ⟨he, ho⟩ := oddDesignatedSummandsCount_two_dissection
  have he' := congrArg red he
  have ho' := congrArg red ho
  simp only [map_mul, map_pow] at he' ho'
  have heven : red (𝔣 1 ^ 2 * 𝔣 3 ^ 2 *
      PowerSeries.mk (fun k => oddDesignatedSummandsCount (2 * k))) = 𝔉 4 ^ 2 := by
    apply ((hunit 12 (by decide)).pow 2).mul_right_cancel
    simp only [map_mul, map_pow]
    rw [mul_right_comm, he', h₆]
  have hodd : red (PowerSeries.mk (fun k => oddDesignatedSummandsCount (2 * k + 1))) =
      𝔉 6 ^ 2 := by
    apply (((hunit 2 (by decide)).pow 6).mul ((hunit 6 (by decide)).pow 2)).mul_left_cancel
    rw [h₁, ← h₂, ← h₆] at ho'
    convert ho' using 1 <;> ring
  constructor
  · apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
    simpa only [← map_pow, coeff_map, Int.coe_castRingHom] using congrArg (coeff n) heven
  · apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
    simpa only [← map_pow, coeff_map, coeff_mk, Int.coe_castRingHom] using
      congrArg (coeff n) hodd

end

end MetaMathlibExt
