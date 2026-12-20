/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsModEight
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection

/-!
# Divisibility by eight for odd designated-summand partitions

The congruence for `PD₂(64n + 56)` follows by repeated coefficient extraction from the
Euler-product generating series, using the reciprocal and direct two-dissections and
Euler-product congruences modulo powers of two.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 12.
-/

open PowerSeries

namespace MetaMathlibExt

open OddDesignatedSummandsModEight

local notation "S" => (ZMod 8)⟦X⟧
local notation "σ" => expand 2 two_ne_zero (R := ZMod 8)
local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 8))

private noncomputable def extract (r : ℕ) : S →ₗ[ZMod 8] S where
  toFun f := PowerSeries.mk (fun n => coeff (2 * n + r) f)
  map_add' f g := by ext n; simp
  map_smul' a f := by ext n; simp

private theorem extract_expand (r : ℕ) (hr : r < 2) (f : S) :
    extract r (σ f) = if r = 0 then f else 0 := by
  ext n
  simp only [extract, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]
  rcases Nat.eq_zero_or_pos r with rfl | h
  · simp
  · have hr1 : r = 1 := by omega
    subst r
    simp only [one_ne_zero, ↓reduceIte, map_zero]
    exact coeff_expand_of_not_dvd _ _ _ (by omega)

private theorem extract_X_expand (r : ℕ) (hr : r < 2) (f : S) :
    extract r (X * σ f) = if r = 1 then f else 0 := by
  ext n
  simp only [extract, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]
  rcases Nat.eq_zero_or_pos r with rfl | h
  · simp only [zero_ne_one, ↓reduceIte, map_zero, Nat.add_zero]
    cases n with
    | zero => simp
    | succ n =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, coeff_succ_X_mul]
      exact coeff_expand_of_not_dvd _ _ _ (by omega)
  · have hr1 : r = 1 := by omega
    subst r
    simp [coeff_succ_X_mul]

private theorem extract_counts (a b r : ℕ) :
    extract r (countSeries a b) = countSeries (2 * a) (a * r + b) := by
  ext n
  simp only [extract, LinearMap.coe_mk, AddHom.coe_mk, countSeries, coeff_mk, coeff_map]
  congr 2
  ring

private theorem e_eight (k : ℕ) (hk : 0 < k) : eulerUnit k ^ 8 = eulerUnit (2 * k) ^ 4 := by
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, eulerUnit_val k hk, eulerUnit_val (2 * k) (by omega)]
  ext n
  simp only [← map_pow, coeff_map, Int.coe_castRingHom]
  apply (ZMod.intCast_eq_intCast_iff _ _ 8).mpr
  simpa [mul_comm k] using qEulerProduct_iterated_primePower_congruence 2 3 k 1 1
    Nat.prime_two hk (by decide) (by decide) (by decide) n

private theorem e_four (k : ℕ) (hk : 0 < k) :
    Units.map (reduce 4 (by decide)).toMonoidHom (eulerUnit k) ^ 4 =
      Units.map (reduce 4 (by decide)).toMonoidHom (eulerUnit (2 * k)) ^ 2 := by
  apply Units.ext
  change (reduce 4 (by decide) (eulerUnit k : S)) ^ 4 =
    (reduce 4 (by decide) (eulerUnit (2 * k) : S)) ^ 2
  rw [reduce_eulerUnit 4 k (by decide) hk, reduce_eulerUnit 4 (2 * k) (by decide) (by omega)]
  exact map_qEulerProduct_pow_mul_four_zmod_four k 1 hk

private theorem two_of_mod_four (f g : S)
    (h : reduce 4 (by decide) f = reduce 4 (by decide) g) : 2 * f = 2 * g := by
  ext n
  simp only [coeff_ofNat_mul]
  have hc := congrArg (coeff n) h
  simp only [reduce, coeff_map] at hc
  exact (show ∀ a b : ZMod 8, ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) a =
    ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) b → 2 * a = 2 * b from by decide) _ _ hc

private noncomputable def a : Sˣ :=
  eulerUnit 4 ^ (2 : ℤ) * eulerUnit 6 ^ (5 : ℤ) * eulerUnit 1 ^ (-2 : ℤ) * eulerUnit 2 ^ (-1 : ℤ) *
    eulerUnit 3 ^ (-4 : ℤ) * eulerUnit 12 ^ (-2 : ℤ)

private noncomputable def b : Sˣ :=
  eulerUnit 2 ^ (5 : ℤ) * eulerUnit 12 ^ (2 : ℤ) * eulerUnit 1 ^ (-4 : ℤ) * eulerUnit 3 ^ (-2 : ℤ) *
    eulerUnit 4 ^ (-2 : ℤ) * eulerUnit 6 ^ (-1 : ℤ)

private noncomputable def c : Sˣ :=
  eulerUnit 1 * eulerUnit 4 ^ (2 : ℤ) * eulerUnit 6 ^ (4 : ℤ) * eulerUnit 2 ^ (-2 : ℤ) *
    eulerUnit 3 ^ (-1 : ℤ) * eulerUnit 12 ^ (-2 : ℤ)

private noncomputable def d : Sˣ :=
  eulerUnit 2 ^ (4 : ℤ) * eulerUnit 3 * eulerUnit 12 ^ (2 : ℤ) * eulerUnit 1 ^ (-1 : ℤ) *
    eulerUnit 4 ^ (-2 : ℤ) * eulerUnit 6 ^ (-2 : ℤ)

private noncomputable def r : Sˣ := (eulerUnit 1 * eulerUnit 3)⁻¹

local macro "unit_nf" : tactic => `(tactic| (
  simp -failIfUnchanged (disch := decide) only [a, b, c, d, r, Units.val_mul,
    Units.val_pow_eq_pow_val, map_mul, map_pow, expand_eulerUnit_zpow, expand_eulerUnit_val,
    Nat.reduceMul]
  simp -failIfUnchanged only [zpow_negSucc, zpow_natCast,
    ← Units.val_mul, ← Units.val_pow_eq_pow_val]
  first | apply congrArg (fun u : Sˣ => (u : S)) | skip
  apply Additive.ofMul.injective
  simp -failIfUnchanged only [ofMul_mul, ofMul_pow, ofMul_inv, ofMul_zpow, ofMul_one]
  simp -failIfUnchanged only [negSucc_zsmul, natCast_zsmul]
  abel))

private theorem reciprocal_dissection : (r : S) = σ (a : S) + X * σ (b : S) := by
  let U := eulerUnit 1 * eulerUnit 3 * (eulerUnit 2 ^ 4 * eulerUnit 4 * eulerUnit 6 ^ 4 *
    eulerUnit 8 ^ 2 * eulerUnit 12 * eulerUnit 24 ^ 2)
  apply U.isUnit.mul_left_cancel
  have h := congrArg red one_div_f1_f3_two_dissection
  simp only [map_mul, map_pow, map_add, map_X,
    ← eulerUnit_val 1 (by decide), ← eulerUnit_val 2 (by decide), ← eulerUnit_val 3 (by decide),
    ← eulerUnit_val 4 (by decide), ← eulerUnit_val 6 (by decide), ← eulerUnit_val 8 (by decide),
    ← eulerUnit_val 12 (by decide), ← eulerUnit_val 24 (by decide)] at h
  calc
    (U : S) * (r : S) =
        (eulerUnit 2 : S) ^ 4 * eulerUnit 4 * (eulerUnit 6 : S) ^ 4 * (eulerUnit 8 : S) ^ 2 *
          eulerUnit 12 *
          (eulerUnit 24 : S) ^ 2 := by dsimp only [U]; unit_nf
    _ = _ := h
    _ = (U : S) * (σ (a : S) + X * σ (b : S)) := by
      rw [mul_add]
      apply congrArg₂ (fun f g : S => f + g)
      · dsimp only [U]; unit_nf
      · rw [show (U : S) * (X * σ (b : S)) = X * ((U : S) * σ (b : S)) by ring]
        simp only [mul_assoc]
        apply congrArg (fun f : S => X * f)
        dsimp only [U]; unit_nf

private theorem product_dissection :
    ((eulerUnit 1 * eulerUnit 3 : Sˣ) : S) = σ (c : S) - X * σ (d : S) := by
  let U := eulerUnit 2 * eulerUnit 4 ^ 2 * eulerUnit 6 * eulerUnit 8 ^ 2 * eulerUnit 12 ^ 2 *
    eulerUnit 24 ^ 2
  apply U.isUnit.mul_left_cancel
  have h := congrArg red f1_mul_f3_two_dissection
  simp only [map_mul, map_pow, map_sub, map_X,
    ← eulerUnit_val 1 (by decide), ← eulerUnit_val 2 (by decide), ← eulerUnit_val 3 (by decide),
    ← eulerUnit_val 4 (by decide), ← eulerUnit_val 6 (by decide), ← eulerUnit_val 8 (by decide),
    ← eulerUnit_val 12 (by decide), ← eulerUnit_val 24 (by decide)] at h
  calc
    (U : S) * ((eulerUnit 1 * eulerUnit 3 : Sˣ) : S) =
        (eulerUnit 1 : S) * eulerUnit 3 * eulerUnit 2 * (eulerUnit 4 : S) ^ 2 * eulerUnit 6 *
          (eulerUnit 8 : S) ^ 2 *
          (eulerUnit 12 : S) ^ 2 * (eulerUnit 24 : S) ^ 2 := by
            simp only [U, Units.val_mul, Units.val_pow_eq_pow_val]
            ring
    _ = _ := h
    _ = (U : S) * (σ (c : S) - X * σ (d : S)) := by
      rw [mul_sub]
      apply congrArg₂ (fun f g : S => f - g)
      · dsimp only [U]; unit_nf
      · rw [show (U : S) * (X * σ (d : S)) = X * ((U : S) * σ (d : S)) by ring]
        simp only [mul_assoc]
        apply congrArg (fun f : S => X * f)
        dsimp only [U]; unit_nf

private theorem extract_even_square (U A B : S) :
    extract 0 (σ U * (σ A + X * σ B) ^ 2) = U * A ^ 2 + X * U * B ^ 2 := by
  have h : σ U * (σ A + X * σ B) ^ 2 =
      σ (U * A ^ 2 + X * U * B ^ 2) + X * σ (2 * U * A * B) := by
    simp only [map_add, map_mul, map_pow, map_ofNat, expand_X]
    ring
  rw [h, map_add, extract_expand 0 (by decide), extract_X_expand 0 (by decide)]
  simp

private theorem extract_even_fourth (U A B : S) :
    extract 0 (σ U * (σ A + X * σ B) ^ 4) =
      U * A ^ 4 + 6 * X * U * A ^ 2 * B ^ 2 + X ^ 2 * U * B ^ 4 := by
  have h : σ U * (σ A + X * σ B) ^ 4 =
      σ (U * A ^ 4 + 6 * X * U * A ^ 2 * B ^ 2 + X ^ 2 * U * B ^ 4) +
        X * σ (4 * U * A ^ 3 * B + 4 * X * U * A * B ^ 3) := by
    simp only [map_add, map_mul, map_pow, map_ofNat, expand_X]
    ring
  rw [h, map_add, extract_expand 0 (by decide), extract_X_expand 0 (by decide)]
  simp

private noncomputable def t : Sˣ := eulerUnit 2 ^ 2 * eulerUnit 3 ^ 4 * eulerUnit 6 ^ (-2 : ℤ)

private theorem counts_two : countSeries 2 0 = σ (t : S) * (r : S) ^ 2 := by
  let U := eulerUnit 1 ^ 2 * eulerUnit 3 ^ 2 * eulerUnit 12 ^ 2
  apply U.isUnit.mul_left_cancel
  have h := congrArg red oddDesignatedSummandsCount_two_dissection.1
  simp only [map_mul, map_pow, ← eulerUnit_val 1 (by decide), ← eulerUnit_val 3 (by decide),
    ← eulerUnit_val 4 (by decide), ← eulerUnit_val 6 (by decide),
    ← eulerUnit_val 12 (by decide)] at h
  calc
    (U : S) * countSeries 2 0 = (eulerUnit 4 : S) ^ 2 * (eulerUnit 6 : S) ^ 4 := by
      simpa only [U, Units.val_mul, Units.val_pow_eq_pow_val, countSeries, Nat.add_zero] using h
    _ = (U : S) * (σ (t : S) * (r : S) ^ 2) := by
      dsimp only [U, t]
      unit_nf

private noncomputable def v : Sˣ :=
  eulerUnit 1 ^ (8 : ℤ) * eulerUnit 6 ^ (4 : ℤ) * eulerUnit 2 ^ (-4 : ℤ) * eulerUnit 3 ^ (-4 : ℤ)

private theorem counts_four :
    countSeries 4 0 = (eulerUnit 4 : S) ^ 4 * (r : S) ^ 4 + X * σ (v : S) := by
  have h := congrArg (extract 0) counts_two
  rw [extract_counts, reciprocal_dissection, extract_even_square] at h
  have hA : t * a ^ 2 = eulerUnit 4 ^ 4 * r ^ 4 := by
    calc
      _ = eulerUnit 4 ^ 4 * r ^ 4 * (eulerUnit 6 ^ 8 * (eulerUnit 12 ^ 4)⁻¹) := by
        dsimp only [t]; unit_nf
      _ = _ := by rw [e_eight 6 (by decide)]; simp
  have hB : (t : S) * (b : S) ^ 2 = σ (v : S) := by
    calc
      _ = (↑(eulerUnit 2 ^ 12 * eulerUnit 12 ^ 4 * (eulerUnit 1 ^ 8)⁻¹ * eulerUnit 4 ^ (-4 : ℤ) *
        eulerUnit 6 ^ (-4 : ℤ)) : S) := by dsimp only [t]; unit_nf
      _ = _ := by rw [e_eight 1 (by decide)]; dsimp only [v]; unit_nf
  simpa only [show (t : S) * (a : S) ^ 2 = (eulerUnit 4 : S) ^ 4 * (r : S) ^ 4 by
    exact congrArg (fun u : Sˣ => (u : S)) hA, mul_assoc, hB] using h

private noncomputable def w₁ : Sˣ :=
  eulerUnit 2 ^ (8 : ℤ) * eulerUnit 3 ^ (12 : ℤ) * eulerUnit 1 ^ (-4 : ℤ) * eulerUnit 6 ^ (-8 : ℤ)

private noncomputable def w₃ : Sˣ :=
  eulerUnit 1 ^ (16 : ℤ) * eulerUnit 6 ^ (8 : ℤ) * eulerUnit 2 ^ (-8 : ℤ) * eulerUnit 3 ^ (-8 : ℤ)

private noncomputable def m : Sˣ := eulerUnit 1 ^ 6 * eulerUnit 3 ^ 2

private theorem even_a_fourth : (eulerUnit 2 : S) ^ 4 * (a : S) ^ 4 = σ (w₁ : S) := by
  calc
    _ = (↑(eulerUnit 4 ^ 8 * eulerUnit 6 ^ 20 * (eulerUnit 1 ^ 8)⁻¹ * (eulerUnit 3 ^ 8)⁻¹ ^ 2 *
      eulerUnit 12 ^ (-8 : ℤ)) : S) := by unit_nf
    _ = _ := by
      rw [e_eight 1 (by decide), e_eight 3 (by decide)]
      dsimp only [w₁]; unit_nf

private theorem even_b_fourth : (eulerUnit 2 : S) ^ 4 * (b : S) ^ 4 = σ (w₃ : S) := by
  calc
    _ = (↑(eulerUnit 2 ^ 24 * eulerUnit 12 ^ 8 * (eulerUnit 1 ^ 8)⁻¹ ^ 2 * (eulerUnit 3 ^ 8)⁻¹ *
      eulerUnit 4 ^ (-8 : ℤ) * eulerUnit 6 ^ (-4 : ℤ)) : S) := by unit_nf
    _ = _ := by
      rw [e_eight 1 (by decide), e_eight 3 (by decide)]
      dsimp only [w₃]; unit_nf

private theorem middle_mod_four :
    Units.map (reduce 4 (by decide)).toMonoidHom (eulerUnit 2 ^ 4 * a ^ 2 * b ^ 2) =
      Units.map (reduce 4 (by decide)).toMonoidHom (eulerUnit 2 ^ 6 * eulerUnit 6 ^ 2) := by
  let ρ := Units.map (reduce 4 (by decide)).toMonoidHom
  change ρ (eulerUnit 2 ^ 4 * a ^ 2 * b ^ 2) = ρ (eulerUnit 2 ^ 6 * eulerUnit 6 ^ 2)
  calc
    _ = ρ (eulerUnit 2) ^ 12 * ρ (eulerUnit 6) ^ 8 * (ρ (eulerUnit 1) ^ 4)⁻¹ ^ 3 *
      (ρ (eulerUnit 3) ^ 4)⁻¹ ^ 3 := by
        simp only [a, b, map_mul, map_pow, map_zpow]
        unit_nf
    _ = _ := by
      rw [e_four 1 (by decide), e_four 3 (by decide)]
      simp only [map_mul, map_pow]
      unit_nf

private theorem counts_sixteen_eight : countSeries 16 8 = 6 * (m : S) := by
  have h := congrArg (extract 0) counts_four
  rw [extract_counts, map_add, extract_X_expand 0 (by decide)] at h
  rw [← expand_eulerUnit_val 2 (by decide), ← map_pow, reciprocal_dissection,
    extract_even_fourth] at h
  simp only [zero_ne_one, ↓reduceIte, add_zero] at h
  have h₂ := two_of_mod_four (↑(eulerUnit 2 ^ 4 * a ^ 2 * b ^ 2) : S)
    (↑(eulerUnit 2 ^ 6 * eulerUnit 6 ^ 2) : S)
      (congrArg (fun u : (ZMod 4)⟦X⟧ˣ => (u : (ZMod 4)⟦X⟧)) middle_mod_four)
  have h₆ : 6 * (eulerUnit 2 : S) ^ 4 * (a : S) ^ 2 * (b : S) ^ 2 = 6 * σ (m : S) := by
    have hm : σ (m : S) = (eulerUnit 2 : S) ^ 6 * (eulerUnit 6 : S) ^ 2 := by
      simp only [m, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
        expand_eulerUnit_val 1 (by decide), expand_eulerUnit_val 3 (by decide), Nat.reduceMul]
    rw [hm]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h₂
    linear_combination 3 * h₂
  calc
    countSeries 16 8 = extract 1 (countSeries 8 0) := (extract_counts 8 0 1).symm
    _ = extract 1 (σ (w₁ : S) + X * (6 * σ (m : S)) + X ^ 2 * σ (w₃ : S)) := by
      rw [h]
      congr 1
      calc
        _ = (eulerUnit 2 : S) ^ 4 * (a : S) ^ 4 +
          X * (6 * (eulerUnit 2 : S) ^ 4 * (a : S) ^ 2 * (b : S) ^ 2) +
          X ^ 2 * ((eulerUnit 2 : S) ^ 4 * (b : S) ^ 4) := by ring
        _ = _ := by rw [even_a_fourth, h₆, even_b_fourth]
    _ = extract 1 (σ (w₁ : S) + X * σ (6 * (m : S)) + σ (X * (w₃ : S))) := by
      simp only [map_mul, map_ofNat, expand_X]
    _ = 6 * (m : S) := by
      rw [map_add, map_add, extract_expand 1 (by decide),
        extract_X_expand 1 (by decide), extract_expand 1 (by decide)]
      simp

private theorem extract_odd_square (U A B : S) :
    extract 1 (σ U * (σ A - X * σ B) ^ 2) = -2 * U * A * B := by
  have h : σ U * (σ A - X * σ B) ^ 2 =
      σ (U * A ^ 2 + X * U * B ^ 2) + X * σ (-2 * U * A * B) := by
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, expand_X]
    ring
  rw [h, map_add, extract_expand 1 (by decide), extract_X_expand 1 (by decide)]
  simp

private theorem counts_thirtyTwo_twentyFour :
    countSeries 32 24 = 4 * σ (↑(eulerUnit 1 ^ 3 * eulerUnit 3 ^ 2) : S) := by
  let s := eulerUnit 1 * eulerUnit 3
  let ρ := Units.map (reduce 4 (by decide)).toMonoidHom
  have hm : m = eulerUnit 1 ^ 4 * s ^ 2 := by dsimp only [m, s]; unit_nf
  have hp : ρ m = ρ (eulerUnit 2 ^ 2 * s ^ 2) := by
    simp only [hm, map_mul, map_pow]
    dsimp only [ρ]
    rw [e_four 1 (by decide)]
  have h₂ := two_of_mod_four (m : S) (↑(eulerUnit 2 ^ 2 * s ^ 2) : S)
    (congrArg (fun u : (ZMod 4)⟦X⟧ˣ => (u : (ZMod 4)⟦X⟧)) hp)
  have hg : countSeries 16 8 = σ (6 * (eulerUnit 1 : S) ^ 2) *
      (σ (c : S) - X * σ (d : S)) ^ 2 := by
    rw [counts_sixteen_eight]
    have hs : (s : S) = σ (c : S) - X * σ (d : S) := product_dissection
    rw [← hs]
    simp only [map_mul, map_ofNat, map_pow, expand_eulerUnit_val 1 (by decide), Nat.reduceMul]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h₂
    linear_combination 3 * h₂
  have he : countSeries 32 24 = -12 * (eulerUnit 1 : S) ^ 2 * (c : S) * (d : S) := by
    have h := congrArg (extract 1) hg
    rw [extract_counts, extract_odd_square] at h
    simpa only [show (-2 : S) * (6 * (eulerUnit 1 : S) ^ 2) = -12 * (eulerUnit 1 : S) ^ 2 by ring]
      using h
  have hcd : c * d = eulerUnit 2 ^ 2 * eulerUnit 6 ^ 2 := by unit_nf
  have hnum : (-12 : S) = 4 := by
    have h : (-12 : ZMod 8) = 4 := by decide
    simpa only [map_neg, map_ofNat] using congrArg (PowerSeries.C (R := ZMod 8)) h
  rw [he, hnum]
  have hr : reduce 2 (by decide) (↑(eulerUnit 1 ^ 2 * eulerUnit 2 ^ 2 * eulerUnit 6 ^ 2) : S) =
      reduce 2 (by decide) (↑(eulerUnit 2 ^ 3 * eulerUnit 6 ^ 2) : S) := by
    have hu : Units.map (reduce 2 (by decide)).toMonoidHom
        (eulerUnit 1 ^ 2 * eulerUnit 2 ^ 2 * eulerUnit 6 ^ 2) =
      Units.map (reduce 2 (by decide)).toMonoidHom (eulerUnit 2 ^ 3 * eulerUnit 6 ^ 2) := by
      simp only [map_mul, map_pow]
      rw [eulerUnit_sq_mod_two 1 (by decide)]
      rw [← pow_succ']
    exact congrArg (fun u : (ZMod 2)⟦X⟧ˣ => (u : (ZMod 2)⟦X⟧)) hu
  have h₄ := four_mul_eq_of_reduce_two_eq _ _ hr
  calc
    4 * (eulerUnit 1 : S) ^ 2 * (c : S) * (d : S) =
        4 * (↑(eulerUnit 1 ^ 2 * eulerUnit 2 ^ 2 * eulerUnit 6 ^ 2) : S) := by
      rw [show 4 * (eulerUnit 1 : S) ^ 2 * (c : S) * (d : S) =
        4 * (eulerUnit 1 : S) ^ 2 * ((c : S) * (d : S)) by ring,
        ← Units.val_mul, hcd]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val]
      ring
    _ = 4 * (↑(eulerUnit 2 ^ 3 * eulerUnit 6 ^ 2) : S) := h₄
    _ = _ := by
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
        expand_eulerUnit_val 1 (by decide), expand_eulerUnit_val 3 (by decide), Nat.reduceMul]

/-- **$\mathrm{PD}_2(64n + 56)$ is divisible by 8.** Write $\mathrm{PD}_2(m)$ for the number of
partitions of $m$ with designated summands in which every part is odd. For every natural number $n$,
$\mathrm{PD}_2(64n + 56) \equiv 0 \pmod 8$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 12
(`integers-2024-A16-thm-12`). -/
public theorem oddDesignatedSummandsCount_sixtyFour_mul_add_fiftySix (n : ℕ) :
    oddDesignatedSummandsCount (64 * n + 56) ≡ 0 [ZMOD 8] := by
  have h := congrArg (extract 1) counts_thirtyTwo_twentyFour
  have hs : 4 * σ (↑(eulerUnit 1 ^ 3 * eulerUnit 3 ^ 2) : S) =
      σ (4 * (↑(eulerUnit 1 ^ 3 * eulerUnit 3 ^ 2) : S)) := by rw [map_mul, map_ofNat]
  rw [extract_counts, hs, extract_expand 1 (by decide)] at h
  have hc := congrArg (coeff n) h
  simp only [countSeries, coeff_map, coeff_mk, Int.coe_castRingHom] at hc
  exact (ZMod.intCast_eq_intCast_iff _ _ 8).mp (by simpa using hc)

end MetaMathlibExt
