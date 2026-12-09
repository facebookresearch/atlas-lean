/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct

/-!
# The internal congruence modulo eight for odd designated-summand partitions

The reciprocal Euler-product dissection gives the fourfold coefficient series modulo eight.
Two further extractions of even coefficients recover that same series.

## References

* James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
  Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 13.
-/

open PowerSeries

namespace MetaMathlibExt

local notation "S" => (ZMod 8)⟦X⟧
local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 8))
local notation "σ" => expand 2 two_ne_zero (R := ZMod 8)

private noncomputable def eulerUnit (k : ℕ) : Sˣ :=
  if hk : 0 < k then (by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
      constantCoeff_qEulerProduct hk, map_one]
    exact isUnit_one :
      IsUnit (red (qEulerProduct k))).unit else 1

private lemma eulerUnit_val (k : ℕ) (hk : 0 < k) :
    (eulerUnit k : S) = red (qEulerProduct k) := by
  simp only [eulerUnit, dite_eq_left hk, IsUnit.unit_spec]

private noncomputable def expandUnit : Sˣ →* Sˣ := Units.map (σ).toMonoidHom

private lemma expandUnit_euler (k : ℕ) (hk : 0 < k) :
    expandUnit (eulerUnit k) = eulerUnit (2 * k) := by
  apply Units.ext
  change σ (eulerUnit k : S) = (eulerUnit (2 * k) : S)
  rw [eulerUnit_val k hk, eulerUnit_val (2 * k) (by omega), ← map_expand,
    expand_qEulerProduct 2 k two_ne_zero (by omega)]

private noncomputable def evenSeries (F : S) : S := mk fun n => coeff (2 * n) F

private noncomputable def oddSeries (F : S) : S := mk fun n => coeff (2 * n + 1) F

private lemma series_split (F : S) : F = σ (evenSeries F) + X * σ (oddSeries F) := by
  ext n
  simp only [map_add]
  by_cases h : 2 ∣ n
  · obtain ⟨j, rfl⟩ := h
    rw [coeff_expand_mul]
    cases j with
    | zero => simp [evenSeries]
    | succ j =>
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, coeff_succ_X_mul,
        coeff_expand_of_not_dvd _ _ _ (by omega), add_zero]
      simp [evenSeries, Nat.mul_add, Nat.add_assoc]
  · obtain ⟨j, hj⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
    rw [coeff_expand_of_not_dvd _ _ _ h, hj, coeff_succ_X_mul, coeff_expand_mul]
    simp [oddSeries]

private lemma evenSeries_split (U V : S) : evenSeries (σ U + X * σ V) = U := by
  ext n
  simp only [evenSeries, coeff_mk, map_add, coeff_expand_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, coeff_succ_X_mul,
      coeff_expand_of_not_dvd _ _ _ (by omega), add_zero]

private lemma evenSeries_expand_mul (U V : S) :
    evenSeries (σ U * V) = U * evenSeries V := by
  have h : σ U * V = σ (U * evenSeries V) + X * σ (U * oddSeries V) := by
    conv_lhs => rw [series_split V]
    simp only [map_mul]
    ring
  rw [h, evenSeries_split]

private noncomputable def countSeries (k : ℕ) : S :=
  red (mk fun n => oddDesignatedSummandsCount (k * n))

private lemma evenSeries_count (k : ℕ) : evenSeries (countSeries k) = countSeries (2 * k) := by
  ext n
  simp [evenSeries, countSeries, Nat.mul_assoc, Nat.mul_left_comm]

private noncomputable def reciprocal : Sˣ := (eulerUnit 1 * eulerUnit 3)⁻¹

private noncomputable def dissectionEven : Sˣ :=
  eulerUnit 4 ^ 2 * eulerUnit 6 ^ 5 /
    (eulerUnit 1 ^ 2 * eulerUnit 2 * eulerUnit 3 ^ 4 * eulerUnit 12 ^ 2)

private noncomputable def dissectionOdd : Sˣ :=
  eulerUnit 2 ^ 5 * eulerUnit 12 ^ 2 /
    (eulerUnit 1 ^ 4 * eulerUnit 3 ^ 2 * eulerUnit 4 ^ 2 * eulerUnit 6)

private lemma reciprocal_split :
    (reciprocal : S) = σ (dissectionEven : S) + X * σ (dissectionOdd : S) := by
  let D := eulerUnit 2 ^ 4 * eulerUnit 4 * eulerUnit 6 ^ 4 * eulerUnit 8 ^ 2 *
    eulerUnit 12 * eulerUnit 24 ^ 2
  have hA : expandUnit dissectionEven * D =
      eulerUnit 2 ^ 2 * eulerUnit 8 ^ 4 * eulerUnit 12 ^ 6 := by
    apply Additive.ofMul.injective
    simp (disch := decide) only [dissectionEven, D, map_div, map_mul, map_pow,
      expandUnit_euler, ofMul_mul, ofMul_pow, ofMul_div, Nat.reduceMul]
    abel
  have hB : expandUnit dissectionOdd * D =
      eulerUnit 4 ^ 6 * eulerUnit 6 ^ 2 * eulerUnit 24 ^ 4 := by
    apply Additive.ofMul.injective
    simp (disch := decide) only [dissectionOdd, D, map_div, map_mul, map_pow,
      expandUnit_euler, ofMul_mul, ofMul_pow, ofMul_div, Nat.reduceMul]
    abel
  have hr := congrArg red one_div_f1_f3_two_dissection
  simp (disch := decide) only [map_mul, map_pow, map_add, map_X, ← eulerUnit_val] at hr
  apply D.isUnit.mul_right_cancel
  apply (eulerUnit 1 * eulerUnit 3).isUnit.mul_left_cancel
  calc
    ↑(eulerUnit 1 * eulerUnit 3) * ((reciprocal : S) * ↑D) = ↑D := by
      rw [← mul_assoc, ← Units.val_mul]
      simp [reciprocal]
    _ = ↑(eulerUnit 1 * eulerUnit 3) *
        ((σ (dissectionEven : S) + X * σ (dissectionOdd : S)) * ↑D) := by
      have hA' := congrArg (fun u : Sˣ => (u : S)) hA
      have hB' := congrArg (fun u : Sˣ => (u : S)) hB
      change σ (dissectionEven : S) * ↑D = _ at hA'
      change σ (dissectionOdd : S) * ↑D = _ at hB'
      rw [add_mul, mul_assoc X, hA', hB']
      simp only [D, Units.val_mul, Units.val_pow_eq_pow_val]
      linear_combination hr

private lemma eulerUnit_shift (k m : ℕ) (hk : 0 < k) :
    eulerUnit k ^ (8 * m) = eulerUnit (2 * k) ^ (4 * m) := by
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, eulerUnit_val k hk,
    eulerUnit_val (2 * k) (by omega)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · ext n
    simp only [← map_pow, coeff_map, Int.coe_castRingHom]
    apply (ZMod.intCast_eq_intCast_iff _ _ 8).mpr
    simpa [Nat.mul_comm k] using qEulerProduct_iterated_primePower_congruence
      2 3 k 1 m Nat.prime_two hk (by decide) hm (by decide) n

private lemma quotient_of_equation (N D : Sˣ) (V : S) (h : (D : S) * V = N) :
    V = (N / D : Sˣ) := by
  apply D.isUnit.mul_left_cancel
  rw [h, ← Units.val_mul]
  congr 1
  simp [div_eq_mul_inv, mul_left_comm]

private lemma countSeries_two :
    countSeries 2 = (eulerUnit 4 ^ 2 * eulerUnit 6 ^ 4 /
      (eulerUnit 1 ^ 2 * eulerUnit 3 ^ 2 * eulerUnit 12 ^ 2) : Sˣ) := by
  apply quotient_of_equation
  have h := congrArg red oddDesignatedSummandsCount_two_dissection.1
  simpa (disch := decide) only [map_mul, map_pow, ← eulerUnit_val,
    Units.val_mul, Units.val_pow_eq_pow_val, countSeries] using h

private noncomputable def evenMultiplier : Sˣ :=
  eulerUnit 2 ^ 2 * eulerUnit 3 ^ 4 / eulerUnit 6 ^ 2

private lemma countSeries_four_dissection :
    countSeries 4 = (evenMultiplier : S) *
      ((dissectionEven : S) ^ 2 + X * (dissectionOdd : S) ^ 2) := by
  have h : countSeries 2 = σ (evenMultiplier : S) * (reciprocal : S) ^ 2 := by
    rw [countSeries_two]
    change ((eulerUnit 4 ^ 2 * eulerUnit 6 ^ 4 /
      (eulerUnit 1 ^ 2 * eulerUnit 3 ^ 2 * eulerUnit 12 ^ 2)) : Sˣ).val =
      (expandUnit evenMultiplier * reciprocal ^ 2).val
    congr 1
    apply Additive.ofMul.injective
    simp (disch := decide) only [evenMultiplier, reciprocal, map_div, map_mul, map_pow,
      expandUnit_euler, ofMul_mul, ofMul_pow, ofMul_div, ofMul_inv, Nat.reduceMul]
    abel
  have hs : (σ (dissectionEven : S) + X * σ (dissectionOdd : S)) ^ 2 =
      σ ((dissectionEven : S) ^ 2 + X * (dissectionOdd : S) ^ 2) +
        X * σ (2 * (dissectionEven : S) * (dissectionOdd : S)) := by
    simp only [map_add, map_mul, map_pow, map_ofNat, expand_X]
    ring
  rw [← evenSeries_count 2, h, evenSeries_expand_mul, reciprocal_split, hs, evenSeries_split]

private lemma evenMultiplier_even :
    evenMultiplier * dissectionEven ^ 2 = eulerUnit 4 ^ 4 * reciprocal ^ 4 := by
  calc
    _ = eulerUnit 4 ^ 4 * eulerUnit 6 ^ 8 /
        (eulerUnit 1 ^ 4 * eulerUnit 3 ^ 4 * eulerUnit 12 ^ 4) := by
      apply Additive.ofMul.injective
      simp only [evenMultiplier, dissectionEven, ofMul_mul, ofMul_pow, ofMul_div]
      abel
    _ = _ := by
      rw [show eulerUnit 6 ^ 8 = eulerUnit 12 ^ 4 from eulerUnit_shift 6 1 (by decide)]
      apply Additive.ofMul.injective
      simp only [reciprocal, ofMul_mul, ofMul_pow, ofMul_div, ofMul_inv]
      abel

private lemma evenMultiplier_odd :
    evenMultiplier * dissectionOdd ^ 2 = eulerUnit 12 ^ 4 / eulerUnit 6 ^ 4 := by
  calc
    _ = eulerUnit 2 ^ 12 * eulerUnit 12 ^ 4 /
        (eulerUnit 1 ^ 8 * eulerUnit 4 ^ 4 * eulerUnit 6 ^ 4) := by
      apply Additive.ofMul.injective
      simp only [evenMultiplier, dissectionOdd, ofMul_mul, ofMul_pow, ofMul_div]
      abel
    _ = _ := by
      rw [show eulerUnit 1 ^ 8 = eulerUnit 2 ^ 4 from eulerUnit_shift 1 1 (by decide),
        ← show eulerUnit 2 ^ 8 = eulerUnit 4 ^ 4 from eulerUnit_shift 2 1 (by decide)]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_pow, ofMul_div]
      abel

private lemma countSeries_four :
    countSeries 4 = ((eulerUnit 4 ^ 4 * reciprocal ^ 4 : Sˣ) : S) +
      X * ((eulerUnit 12 ^ 4 / eulerUnit 6 ^ 4 : Sˣ) : S) := by
  have h : (evenMultiplier : S) *
      ((dissectionEven : S) ^ 2 + X * (dissectionOdd : S) ^ 2) =
      ((evenMultiplier * dissectionEven ^ 2 : Sˣ) : S) +
        X * ((evenMultiplier * dissectionOdd ^ 2 : Sˣ) : S) := by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  rw [countSeries_four_dissection, h, evenMultiplier_even, evenMultiplier_odd]

private lemma fourth_even_identity :
    eulerUnit 2 ^ 4 * dissectionEven ^ 4 =
      expandUnit (eulerUnit 4 ^ 4 * reciprocal ^ 4) := by
  have h : expandUnit (eulerUnit 4 ^ 4 * reciprocal ^ 4) =
      eulerUnit 8 ^ 4 / (eulerUnit 2 ^ 4 * eulerUnit 6 ^ 4) := by
    apply Additive.ofMul.injective
    simp (disch := decide) only [reciprocal, map_mul, map_pow, map_inv, expandUnit_euler,
      ofMul_mul, ofMul_pow, ofMul_inv, ofMul_div, Nat.reduceMul]
    abel
  rw [h]
  calc
    _ = eulerUnit 4 ^ 8 * eulerUnit 6 ^ 20 /
        (eulerUnit 1 ^ 8 * eulerUnit 3 ^ 16 * eulerUnit 12 ^ 8) := by
      apply Additive.ofMul.injective
      simp only [dissectionEven, ofMul_mul, ofMul_pow, ofMul_div]
      abel
    _ = _ := by
      rw [show eulerUnit 4 ^ 8 = eulerUnit 8 ^ 4 from eulerUnit_shift 4 1 (by decide),
        show eulerUnit 1 ^ 8 = eulerUnit 2 ^ 4 from eulerUnit_shift 1 1 (by decide),
        show eulerUnit 3 ^ 16 = eulerUnit 6 ^ 8 from eulerUnit_shift 3 2 (by decide),
        ← show eulerUnit 6 ^ 16 = eulerUnit 12 ^ 8 from eulerUnit_shift 6 2 (by decide)]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_pow, ofMul_div]
      abel

private lemma fourth_odd_identity :
    eulerUnit 2 ^ 4 * dissectionOdd ^ 4 =
      expandUnit (eulerUnit 12 ^ 4 / eulerUnit 6 ^ 4) := by
  have h : expandUnit (eulerUnit 12 ^ 4 / eulerUnit 6 ^ 4) =
      eulerUnit 24 ^ 4 / eulerUnit 12 ^ 4 := by
    simp (disch := decide) only [map_div, map_pow, expandUnit_euler, Nat.reduceMul]
  rw [h]
  calc
    _ = eulerUnit 2 ^ 24 * eulerUnit 12 ^ 8 /
        (eulerUnit 1 ^ 16 * eulerUnit 3 ^ 8 * eulerUnit 4 ^ 8 * eulerUnit 6 ^ 4) := by
      apply Additive.ofMul.injective
      simp only [dissectionOdd, ofMul_mul, ofMul_pow, ofMul_div]
      abel
    _ = _ := by
      rw [show eulerUnit 1 ^ 16 = eulerUnit 2 ^ 8 from eulerUnit_shift 1 2 (by decide),
        show eulerUnit 3 ^ 8 = eulerUnit 6 ^ 4 from eulerUnit_shift 3 1 (by decide),
        ← show eulerUnit 2 ^ 16 = eulerUnit 4 ^ 8 from eulerUnit_shift 2 2 (by decide),
        show eulerUnit 12 ^ 8 = eulerUnit 24 ^ 4 from eulerUnit_shift 12 1 (by decide),
        ← show eulerUnit 6 ^ 8 = eulerUnit 12 ^ 4 from eulerUnit_shift 6 1 (by decide)]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_pow, ofMul_div]
      abel

private lemma six_fourth_expand (F : S) : ∃ V : S, (6 : S) * F ^ 4 = σ V := by
  let A := evenSeries F
  let B := oddSeries F
  refine ⟨6 * A ^ 4 + 36 * X * A ^ 2 * B ^ 2 + 6 * X ^ 2 * B ^ 4, ?_⟩
  have h8 : (8 : S) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (PowerSeries.C (R := ZMod 8)) (by decide : (8 : ZMod 8) = 0)
  calc
    (6 : S) * F ^ 4 =
        σ (6 * A ^ 4 + 36 * X * A ^ 2 * B ^ 2 + 6 * X ^ 2 * B ^ 4) +
          8 * (3 * X * σ A ^ 3 * σ B + 3 * X ^ 3 * σ A * σ B ^ 3) := by
      conv_lhs => rw [series_split F]
      simp only [map_add, map_mul, map_pow, map_ofNat, expand_X]
      dsimp only [A, B]
      ring
    _ = _ := by rw [h8, zero_mul, add_zero]

private lemma reciprocal_fourth :
    (reciprocal : S) ^ 4 =
      σ ((dissectionEven : S) ^ 4 + 6 * X * (dissectionEven : S) ^ 2 *
        (dissectionOdd : S) ^ 2 + X ^ 2 * (dissectionOdd : S) ^ 4) +
      X * σ (4 * (dissectionEven : S) ^ 3 * (dissectionOdd : S) +
        4 * X * (dissectionEven : S) * (dissectionOdd : S) ^ 3) := by
  rw [reciprocal_split]
  simp only [map_add, map_mul, map_pow, map_ofNat, expand_X]
  ring

private lemma countSeries_eight :
    countSeries 8 = (eulerUnit 2 : S) ^ 4 *
      ((dissectionEven : S) ^ 4 + 6 * X * (dissectionEven : S) ^ 2 *
        (dissectionOdd : S) ^ 2 + X ^ 2 * (dissectionOdd : S) ^ 4) := by
  have hscale : σ ((eulerUnit 2 : S) ^ 4) = (eulerUnit 4 : S) ^ 4 := by
    have h := congrArg (fun u : Sˣ => (u : S)) (expandUnit_euler 2 (by decide))
    change σ (eulerUnit 2 : S) = (eulerUnit 4 : S) at h
    rw [map_pow, h]
  have hodd : σ ((eulerUnit 6 ^ 4 / eulerUnit 3 ^ 4 : Sˣ) : S) =
      ((eulerUnit 12 ^ 4 / eulerUnit 6 ^ 4 : Sˣ) : S) := by
    change (expandUnit (eulerUnit 6 ^ 4 / eulerUnit 3 ^ 4)).val = _
    simp (disch := decide) only [map_div, map_pow, expandUnit_euler, Nat.reduceMul]
  have hsplit : countSeries 4 =
      σ ((eulerUnit 2 : S) ^ 4 *
        ((dissectionEven : S) ^ 4 + 6 * X * (dissectionEven : S) ^ 2 *
          (dissectionOdd : S) ^ 2 + X ^ 2 * (dissectionOdd : S) ^ 4)) +
      X * σ ((eulerUnit 2 : S) ^ 4 *
        (4 * (dissectionEven : S) ^ 3 * (dissectionOdd : S) +
          4 * X * (dissectionEven : S) * (dissectionOdd : S) ^ 3) +
        ((eulerUnit 6 ^ 4 / eulerUnit 3 ^ 4 : Sˣ) : S)) := by
    rw [countSeries_four]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    rw [← hscale, reciprocal_fourth, ← hodd]
    simp only [map_mul, map_add]
    ring
  rw [← evenSeries_count 4, hsplit, evenSeries_split]

private lemma countSeries_sixteen : countSeries 16 = countSeries 4 := by
  have hunit : eulerUnit 2 ^ 4 * dissectionEven ^ 2 * dissectionOdd ^ 2 =
      (eulerUnit 2 ^ 3 * eulerUnit 6 ^ 2 * reciprocal ^ 3) ^ 4 := by
    apply Additive.ofMul.injective
    simp only [dissectionEven, dissectionOdd, reciprocal, ofMul_mul, ofMul_pow,
      ofMul_div, ofMul_inv]
    abel
  obtain ⟨V, hV⟩ := six_fourth_expand
    ((eulerUnit 2 ^ 3 * eulerUnit 6 ^ 2 * reciprocal ^ 3 : Sˣ) : S)
  have hmiddle : (6 : S) * (eulerUnit 2 : S) ^ 4 * (dissectionEven : S) ^ 2 *
      (dissectionOdd : S) ^ 2 = σ V := by
    calc
      _ = (6 : S) * ((eulerUnit 2 ^ 4 * dissectionEven ^ 2 *
          dissectionOdd ^ 2 : Sˣ) : S) := by
        simp only [Units.val_mul, Units.val_pow_eq_pow_val]
        ring
      _ = _ := by rw [hunit]; exact hV
  have hA := congrArg (fun u : Sˣ => (u : S)) fourth_even_identity
  have hB := congrArg (fun u : Sˣ => (u : S)) fourth_odd_identity
  change (eulerUnit 2 : S) ^ 4 * (dissectionEven : S) ^ 4 =
    σ ((eulerUnit 4 ^ 4 * reciprocal ^ 4 : Sˣ) : S) at hA
  change (eulerUnit 2 : S) ^ 4 * (dissectionOdd : S) ^ 4 =
    σ ((eulerUnit 12 ^ 4 / eulerUnit 6 ^ 4 : Sˣ) : S) at hB
  have hsplit : countSeries 8 = σ (countSeries 4) + X * σ V := by
    rw [countSeries_eight]
    calc
      _ = (eulerUnit 2 : S) ^ 4 * (dissectionEven : S) ^ 4 +
          X * ((6 : S) * (eulerUnit 2 : S) ^ 4 * (dissectionEven : S) ^ 2 *
            (dissectionOdd : S) ^ 2) +
          X ^ 2 * ((eulerUnit 2 : S) ^ 4 * (dissectionOdd : S) ^ 4) := by ring
      _ = _ := by
        rw [hA, hB, hmiddle, countSeries_four]
        simp only [map_add, map_mul, expand_X]
        ring
  rw [← evenSeries_count 8, hsplit, evenSeries_split]

/-- **Internal congruence $\mathrm{PD}_2(16n) \equiv \mathrm{PD}_2(4n) \pmod 8$.** Write
$\mathrm{PD}_2(m)$ for the number of partitions of $m$ with designated summands in which every part
is odd. For every natural number $n$, $\mathrm{PD}_2(16n) \equiv \mathrm{PD}_2(4n) \pmod 8$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 13
(`integers-2024-A16-thm-13`). -/
public theorem oddDesignatedSummandsCount_sixteen_mul_mod_eight (n : ℕ) :
    oddDesignatedSummandsCount (16 * n) ≡ oddDesignatedSummandsCount (4 * n) [ZMOD 8]
    := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
  simpa only [countSeries, coeff_map, Int.coe_castRingHom, coeff_mk] using
    congrArg (coeff n) countSeries_sixteen

end MetaMathlibExt
