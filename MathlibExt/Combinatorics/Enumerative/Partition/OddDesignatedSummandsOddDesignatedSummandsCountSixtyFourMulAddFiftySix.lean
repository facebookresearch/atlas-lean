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

local notation "S" => (ZMod 8)⟦X⟧
local notation "σ" => expand 2 two_ne_zero (R := ZMod 8)
local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 8))

private theorem euler_isUnit (k : ℕ) (hk : 0 < k) : IsUnit (red (qEulerProduct k)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
    constantCoeff_qEulerProduct hk, map_one]
  exact isUnit_one

@[irreducible] private noncomputable def e (k : ℕ) : Sˣ :=
  if hk : 0 < k then (euler_isUnit k hk).unit else 1

private theorem e_val (k : ℕ) (hk : 0 < k) : (e k : S) = red (qEulerProduct k) := by
  simp only [e, dite_eq_left hk, IsUnit.unit_spec]

private theorem expand_e (k : ℕ) (hk : 0 < k) :
    Units.map (σ : S →* S) (e k) = e (2 * k) := by
  apply Units.ext
  change σ (e k : S) = (e (2 * k) : S)
  rw [e_val k hk, e_val (2 * k) (by omega), ← map_expand,
    expand_qEulerProduct 2 k two_ne_zero (by omega)]

private theorem expand_e_pow (k : ℕ) (z : ℤ) (hk : 0 < k) :
    σ (↑(e k ^ z) : S) = ↑(e (2 * k) ^ z) := by
  have h := congrArg (fun u : Sˣ => (u : S))
    ((Units.map (σ : S →* S)).map_zpow (e k) z)
  change σ (↑(e k ^ z) : S) = ↑((Units.map (σ : S →* S) (e k)) ^ z) at h
  simpa only [expand_e k hk] using h

private theorem expand_e_val (k : ℕ) (hk : 0 < k) : σ (e k : S) = (e (2 * k) : S) := by
  simpa only [zpow_one] using expand_e_pow k 1 hk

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

private noncomputable def counts (a b : ℕ) : S :=
  red (PowerSeries.mk (fun n => oddDesignatedSummandsCount (a * n + b)))

private theorem extract_counts (a b r : ℕ) :
    extract r (counts a b) = counts (2 * a) (a * r + b) := by
  ext n
  simp only [extract, LinearMap.coe_mk, AddHom.coe_mk, counts, coeff_mk, coeff_map]
  congr 2
  ring

private theorem e_eight (k : ℕ) (hk : 0 < k) : e k ^ 8 = e (2 * k) ^ 4 := by
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, e_val k hk, e_val (2 * k) (by omega)]
  ext n
  simp only [← map_pow, coeff_map, Int.coe_castRingHom]
  apply (ZMod.intCast_eq_intCast_iff _ _ 8).mpr
  simpa [mul_comm k] using qEulerProduct_iterated_primePower_congruence 2 3 k 1 1
    Nat.prime_two hk (by decide) (by decide) (by decide) n

private noncomputable def reduction (m : ℕ) (hm : m ∣ 8) : S →+* (ZMod m)⟦X⟧ :=
  PowerSeries.map (ZMod.castHom hm (ZMod m))

private theorem reduction_e (m k : ℕ) (hm : m ∣ 8) (hk : 0 < k) :
    reduction m hm (e k : S) = PowerSeries.map (Int.castRingHom (ZMod m))
      (qEulerProduct k) := by
  rw [e_val k hk]
  ext n
  simp [reduction, coeff_map]

private theorem e_four (k : ℕ) (hk : 0 < k) :
    Units.map (reduction 4 (by decide)).toMonoidHom (e k) ^ 4 =
      Units.map (reduction 4 (by decide)).toMonoidHom (e (2 * k)) ^ 2 := by
  apply Units.ext
  change (reduction 4 (by decide) (e k : S)) ^ 4 =
    (reduction 4 (by decide) (e (2 * k) : S)) ^ 2
  rw [reduction_e 4 k (by decide) hk, reduction_e 4 (2 * k) (by decide) (by omega)]
  exact map_qEulerProduct_pow_mul_four_zmod_four k 1 hk

private theorem e_two (k : ℕ) (hk : 0 < k) :
    Units.map (reduction 2 (by decide)).toMonoidHom (e k) ^ 2 =
      Units.map (reduction 2 (by decide)).toMonoidHom (e (2 * k)) := by
  apply Units.ext
  change (reduction 2 (by decide) (e k : S)) ^ 2 =
    reduction 2 (by decide) (e (2 * k) : S)
  rw [reduction_e 2 k (by decide) hk, reduction_e 2 (2 * k) (by decide) (by omega)]
  ext n
  simp only [← map_pow, coeff_map, Int.coe_castRingHom]
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mpr
  simpa [mul_comm k] using qEulerProduct_iterated_primePower_congruence 2 1 k 1 1
    Nat.prime_two hk (by decide) (by decide) (by decide) n

private theorem two_of_mod_four (f g : S)
    (h : reduction 4 (by decide) f = reduction 4 (by decide) g) : 2 * f = 2 * g := by
  ext n
  simp only [coeff_ofNat_mul]
  have hc := congrArg (coeff n) h
  simp only [reduction, coeff_map] at hc
  exact (show ∀ a b : ZMod 8, ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) a =
    ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) b → 2 * a = 2 * b from by decide) _ _ hc

private theorem four_of_mod_two (f g : S)
    (h : reduction 2 (by decide) f = reduction 2 (by decide) g) : 4 * f = 4 * g := by
  ext n
  simp only [coeff_ofNat_mul]
  have hc := congrArg (coeff n) h
  simp only [reduction, coeff_map] at hc
  exact (show ∀ a b : ZMod 8, ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) a =
    ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) b → 4 * a = 4 * b from by decide) _ _ hc

private noncomputable def a : Sˣ :=
  e 4 ^ (2 : ℤ) * e 6 ^ (5 : ℤ) * e 1 ^ (-2 : ℤ) * e 2 ^ (-1 : ℤ) *
    e 3 ^ (-4 : ℤ) * e 12 ^ (-2 : ℤ)

private noncomputable def b : Sˣ :=
  e 2 ^ (5 : ℤ) * e 12 ^ (2 : ℤ) * e 1 ^ (-4 : ℤ) * e 3 ^ (-2 : ℤ) *
    e 4 ^ (-2 : ℤ) * e 6 ^ (-1 : ℤ)

private noncomputable def c : Sˣ :=
  e 1 * e 4 ^ (2 : ℤ) * e 6 ^ (4 : ℤ) * e 2 ^ (-2 : ℤ) *
    e 3 ^ (-1 : ℤ) * e 12 ^ (-2 : ℤ)

private noncomputable def d : Sˣ :=
  e 2 ^ (4 : ℤ) * e 3 * e 12 ^ (2 : ℤ) * e 1 ^ (-1 : ℤ) *
    e 4 ^ (-2 : ℤ) * e 6 ^ (-2 : ℤ)

private noncomputable def r : Sˣ := (e 1 * e 3)⁻¹

local macro "unit_nf" : tactic => `(tactic| (
  simp -failIfUnchanged (disch := decide) only [a, b, c, d, r, Units.val_mul,
    Units.val_pow_eq_pow_val, map_mul, map_pow, expand_e_pow, expand_e_val, Nat.reduceMul]
  simp -failIfUnchanged only [zpow_negSucc, zpow_natCast,
    ← Units.val_mul, ← Units.val_pow_eq_pow_val]
  first | apply congrArg (fun u : Sˣ => (u : S)) | skip
  apply Additive.ofMul.injective
  simp -failIfUnchanged only [ofMul_mul, ofMul_pow, ofMul_inv, ofMul_zpow, ofMul_one]
  simp -failIfUnchanged only [negSucc_zsmul, natCast_zsmul]
  abel))

private theorem reciprocal_dissection : (r : S) = σ (a : S) + X * σ (b : S) := by
  let U := e 1 * e 3 * (e 2 ^ 4 * e 4 * e 6 ^ 4 * e 8 ^ 2 * e 12 * e 24 ^ 2)
  apply U.isUnit.mul_left_cancel
  have h := congrArg red one_div_f1_f3_two_dissection
  simp only [map_mul, map_pow, map_add, map_X,
    ← e_val 1 (by decide), ← e_val 2 (by decide), ← e_val 3 (by decide),
    ← e_val 4 (by decide), ← e_val 6 (by decide), ← e_val 8 (by decide),
    ← e_val 12 (by decide), ← e_val 24 (by decide)] at h
  calc
    (U : S) * (r : S) =
        (e 2 : S) ^ 4 * e 4 * (e 6 : S) ^ 4 * (e 8 : S) ^ 2 * e 12 *
          (e 24 : S) ^ 2 := by dsimp only [U]; unit_nf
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
    ((e 1 * e 3 : Sˣ) : S) = σ (c : S) - X * σ (d : S) := by
  let U := e 2 * e 4 ^ 2 * e 6 * e 8 ^ 2 * e 12 ^ 2 * e 24 ^ 2
  apply U.isUnit.mul_left_cancel
  have h := congrArg red f1_mul_f3_two_dissection
  simp only [map_mul, map_pow, map_sub, map_X,
    ← e_val 1 (by decide), ← e_val 2 (by decide), ← e_val 3 (by decide),
    ← e_val 4 (by decide), ← e_val 6 (by decide), ← e_val 8 (by decide),
    ← e_val 12 (by decide), ← e_val 24 (by decide)] at h
  calc
    (U : S) * ((e 1 * e 3 : Sˣ) : S) =
        (e 1 : S) * e 3 * e 2 * (e 4 : S) ^ 2 * e 6 * (e 8 : S) ^ 2 *
          (e 12 : S) ^ 2 * (e 24 : S) ^ 2 := by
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

private noncomputable def t : Sˣ := e 2 ^ 2 * e 3 ^ 4 * e 6 ^ (-2 : ℤ)

private theorem counts_two : counts 2 0 = σ (t : S) * (r : S) ^ 2 := by
  let U := e 1 ^ 2 * e 3 ^ 2 * e 12 ^ 2
  apply U.isUnit.mul_left_cancel
  have h := congrArg red oddDesignatedSummandsCount_two_dissection.1
  simp only [map_mul, map_pow, ← e_val 1 (by decide), ← e_val 3 (by decide),
    ← e_val 4 (by decide), ← e_val 6 (by decide), ← e_val 12 (by decide)] at h
  calc
    (U : S) * counts 2 0 = (e 4 : S) ^ 2 * (e 6 : S) ^ 4 := by
      simpa only [U, Units.val_mul, Units.val_pow_eq_pow_val, counts, Nat.add_zero] using h
    _ = (U : S) * (σ (t : S) * (r : S) ^ 2) := by
      dsimp only [U, t]
      unit_nf

private noncomputable def v : Sˣ :=
  e 1 ^ (8 : ℤ) * e 6 ^ (4 : ℤ) * e 2 ^ (-4 : ℤ) * e 3 ^ (-4 : ℤ)

private theorem counts_four : counts 4 0 = (e 4 : S) ^ 4 * (r : S) ^ 4 + X * σ (v : S) := by
  have h := congrArg (extract 0) counts_two
  rw [extract_counts, reciprocal_dissection, extract_even_square] at h
  have hA : t * a ^ 2 = e 4 ^ 4 * r ^ 4 := by
    calc
      _ = e 4 ^ 4 * r ^ 4 * (e 6 ^ 8 * (e 12 ^ 4)⁻¹) := by dsimp only [t]; unit_nf
      _ = _ := by rw [e_eight 6 (by decide)]; simp
  have hB : (t : S) * (b : S) ^ 2 = σ (v : S) := by
    calc
      _ = (↑(e 2 ^ 12 * e 12 ^ 4 * (e 1 ^ 8)⁻¹ * e 4 ^ (-4 : ℤ) *
        e 6 ^ (-4 : ℤ)) : S) := by dsimp only [t]; unit_nf
      _ = _ := by rw [e_eight 1 (by decide)]; dsimp only [v]; unit_nf
  simpa only [show (t : S) * (a : S) ^ 2 = (e 4 : S) ^ 4 * (r : S) ^ 4 by
    exact congrArg (fun u : Sˣ => (u : S)) hA, mul_assoc, hB] using h

private noncomputable def w₁ : Sˣ :=
  e 2 ^ (8 : ℤ) * e 3 ^ (12 : ℤ) * e 1 ^ (-4 : ℤ) * e 6 ^ (-8 : ℤ)

private noncomputable def w₃ : Sˣ :=
  e 1 ^ (16 : ℤ) * e 6 ^ (8 : ℤ) * e 2 ^ (-8 : ℤ) * e 3 ^ (-8 : ℤ)

private noncomputable def m : Sˣ := e 1 ^ 6 * e 3 ^ 2

private theorem even_a_fourth : (e 2 : S) ^ 4 * (a : S) ^ 4 = σ (w₁ : S) := by
  calc
    _ = (↑(e 4 ^ 8 * e 6 ^ 20 * (e 1 ^ 8)⁻¹ * (e 3 ^ 8)⁻¹ ^ 2 *
      e 12 ^ (-8 : ℤ)) : S) := by unit_nf
    _ = _ := by
      rw [e_eight 1 (by decide), e_eight 3 (by decide)]
      dsimp only [w₁]; unit_nf

private theorem even_b_fourth : (e 2 : S) ^ 4 * (b : S) ^ 4 = σ (w₃ : S) := by
  calc
    _ = (↑(e 2 ^ 24 * e 12 ^ 8 * (e 1 ^ 8)⁻¹ ^ 2 * (e 3 ^ 8)⁻¹ *
      e 4 ^ (-8 : ℤ) * e 6 ^ (-4 : ℤ)) : S) := by unit_nf
    _ = _ := by
      rw [e_eight 1 (by decide), e_eight 3 (by decide)]
      dsimp only [w₃]; unit_nf

private theorem middle_mod_four :
    Units.map (reduction 4 (by decide)).toMonoidHom (e 2 ^ 4 * a ^ 2 * b ^ 2) =
      Units.map (reduction 4 (by decide)).toMonoidHom (e 2 ^ 6 * e 6 ^ 2) := by
  let ρ := Units.map (reduction 4 (by decide)).toMonoidHom
  change ρ (e 2 ^ 4 * a ^ 2 * b ^ 2) = ρ (e 2 ^ 6 * e 6 ^ 2)
  calc
    _ = ρ (e 2) ^ 12 * ρ (e 6) ^ 8 * (ρ (e 1) ^ 4)⁻¹ ^ 3 *
      (ρ (e 3) ^ 4)⁻¹ ^ 3 := by
        simp only [a, b, map_mul, map_pow, map_zpow]
        unit_nf
    _ = _ := by
      rw [e_four 1 (by decide), e_four 3 (by decide)]
      simp only [map_mul, map_pow]
      unit_nf

private theorem counts_sixteen_eight : counts 16 8 = 6 * (m : S) := by
  have h := congrArg (extract 0) counts_four
  rw [extract_counts, map_add, extract_X_expand 0 (by decide)] at h
  rw [← expand_e_val 2 (by decide), ← map_pow, reciprocal_dissection,
    extract_even_fourth] at h
  simp only [zero_ne_one, ↓reduceIte, add_zero] at h
  have h₂ := two_of_mod_four (↑(e 2 ^ 4 * a ^ 2 * b ^ 2) : S)
    (↑(e 2 ^ 6 * e 6 ^ 2) : S)
      (congrArg (fun u : (ZMod 4)⟦X⟧ˣ => (u : (ZMod 4)⟦X⟧)) middle_mod_four)
  have h₆ : 6 * (e 2 : S) ^ 4 * (a : S) ^ 2 * (b : S) ^ 2 = 6 * σ (m : S) := by
    have hm : σ (m : S) = (e 2 : S) ^ 6 * (e 6 : S) ^ 2 := by
      simp only [m, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
        expand_e_val 1 (by decide), expand_e_val 3 (by decide), Nat.reduceMul]
    rw [hm]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h₂
    linear_combination 3 * h₂
  calc
    counts 16 8 = extract 1 (counts 8 0) := (extract_counts 8 0 1).symm
    _ = extract 1 (σ (w₁ : S) + X * (6 * σ (m : S)) + X ^ 2 * σ (w₃ : S)) := by
      rw [h]
      congr 1
      calc
        _ = (e 2 : S) ^ 4 * (a : S) ^ 4 +
          X * (6 * (e 2 : S) ^ 4 * (a : S) ^ 2 * (b : S) ^ 2) +
          X ^ 2 * ((e 2 : S) ^ 4 * (b : S) ^ 4) := by ring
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
    counts 32 24 = 4 * σ (↑(e 1 ^ 3 * e 3 ^ 2) : S) := by
  let s := e 1 * e 3
  let ρ := Units.map (reduction 4 (by decide)).toMonoidHom
  have hm : m = e 1 ^ 4 * s ^ 2 := by dsimp only [m, s]; unit_nf
  have hp : ρ m = ρ (e 2 ^ 2 * s ^ 2) := by
    simp only [hm, map_mul, map_pow]
    dsimp only [ρ]
    rw [e_four 1 (by decide)]
  have h₂ := two_of_mod_four (m : S) (↑(e 2 ^ 2 * s ^ 2) : S)
    (congrArg (fun u : (ZMod 4)⟦X⟧ˣ => (u : (ZMod 4)⟦X⟧)) hp)
  have hg : counts 16 8 = σ (6 * (e 1 : S) ^ 2) *
      (σ (c : S) - X * σ (d : S)) ^ 2 := by
    rw [counts_sixteen_eight]
    have hs : (s : S) = σ (c : S) - X * σ (d : S) := product_dissection
    rw [← hs]
    simp only [map_mul, map_ofNat, map_pow, expand_e_val 1 (by decide), Nat.reduceMul]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h₂
    linear_combination 3 * h₂
  have he : counts 32 24 = -12 * (e 1 : S) ^ 2 * (c : S) * (d : S) := by
    have h := congrArg (extract 1) hg
    rw [extract_counts, extract_odd_square] at h
    simpa only [show (-2 : S) * (6 * (e 1 : S) ^ 2) = -12 * (e 1 : S) ^ 2 by ring] using h
  have hcd : c * d = e 2 ^ 2 * e 6 ^ 2 := by unit_nf
  have hnum : (-12 : S) = 4 := by
    have h : (-12 : ZMod 8) = 4 := by decide
    simpa only [map_neg, map_ofNat] using congrArg (PowerSeries.C (R := ZMod 8)) h
  rw [he, hnum]
  have hr : reduction 2 (by decide) (↑(e 1 ^ 2 * e 2 ^ 2 * e 6 ^ 2) : S) =
      reduction 2 (by decide) (↑(e 2 ^ 3 * e 6 ^ 2) : S) := by
    have hu : Units.map (reduction 2 (by decide)).toMonoidHom
        (e 1 ^ 2 * e 2 ^ 2 * e 6 ^ 2) =
      Units.map (reduction 2 (by decide)).toMonoidHom (e 2 ^ 3 * e 6 ^ 2) := by
      simp only [map_mul, map_pow]
      rw [e_two 1 (by decide)]
      rw [← pow_succ']
    exact congrArg (fun u : (ZMod 2)⟦X⟧ˣ => (u : (ZMod 2)⟦X⟧)) hu
  have h₄ := four_of_mod_two _ _ hr
  calc
    4 * (e 1 : S) ^ 2 * (c : S) * (d : S) =
        4 * (↑(e 1 ^ 2 * e 2 ^ 2 * e 6 ^ 2) : S) := by
      rw [show 4 * (e 1 : S) ^ 2 * (c : S) * (d : S) =
        4 * (e 1 : S) ^ 2 * ((c : S) * (d : S)) by ring,
        ← Units.val_mul, hcd]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val]
      ring
    _ = 4 * (↑(e 2 ^ 3 * e 6 ^ 2) : S) := h₄
    _ = _ := by
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
        expand_e_val 1 (by decide), expand_e_val 3 (by decide), Nat.reduceMul]

/-- **$\mathrm{PD}_2(64n + 56)$ is divisible by 8.** Write $\mathrm{PD}_2(m)$ for the number of
partitions of $m$ with designated summands in which every part is odd. For every natural number $n$,
$\mathrm{PD}_2(64n + 56) \equiv 0 \pmod 8$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 12
(`integers-2024-A16-thm-12`). -/
public theorem oddDesignatedSummandsCount_sixtyFour_mul_add_fiftySix (n : ℕ) :
    oddDesignatedSummandsCount (64 * n + 56) ≡ 0 [ZMOD 8] := by
  have h := congrArg (extract 1) counts_thirtyTwo_twentyFour
  have hs : 4 * σ (↑(e 1 ^ 3 * e 3 ^ 2) : S) =
      σ (4 * (↑(e 1 ^ 3 * e 3 ^ 2) : S)) := by rw [map_mul, map_ofNat]
  rw [extract_counts, hs, extract_expand 1 (by decide)] at h
  have hc := congrArg (coeff n) h
  simp only [counts, coeff_map, coeff_mk, Int.coe_castRingHom] at hc
  exact (ZMod.intCast_eq_intCast_iff _ _ 8).mp (by simpa using hc)

end MetaMathlibExt
