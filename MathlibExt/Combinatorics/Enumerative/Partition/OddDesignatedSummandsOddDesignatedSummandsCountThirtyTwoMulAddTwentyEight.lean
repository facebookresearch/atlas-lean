/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection

/-!
# The congruence modulo eight for odd designated-summand partitions at `32n + 28`

The two-dissection of the counting series gives its subseries at multiples of four.
Reducing this identity modulo eight and applying the reciprocal Euler-product dissections
isolates the subseries at `16n + 12`. The dissection of `f₁f₃` then isolates the subseries
at `32n + 28`, where two terms multiplied by four cancel by the Euler-product congruence
modulo two. Quotients are represented by units in the integer power series ring.

## Reference

James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 11.
-/

open PowerSeries

namespace MetaMathlibExt

private noncomputable def eu (k : ℕ+) : ℤ⟦X⟧ˣ :=
  ⟨qEulerProduct k, invOfUnit (qEulerProduct k) 1,
    mul_invOfUnit _ _ (constantCoeff_qEulerProduct k.pos),
    invOfUnit_mul _ _ (constantCoeff_qEulerProduct k.pos)⟩

private lemma eu_val (k : ℕ+) : (eu k : ℤ⟦X⟧) = qEulerProduct k := rfl

private noncomputable def redU (m : ℕ) : ℤ⟦X⟧ˣ →* (ZMod m)⟦X⟧ˣ :=
  Units.map (PowerSeries.map (Int.castRingHom (ZMod m))).toMonoidHom

local notation "e" => eu

private noncomputable def reduce (m : ℕ) : ℤ⟦X⟧ →+* (ZMod m)⟦X⟧ :=
  PowerSeries.map (Int.castRingHom (ZMod m))

local notation "r" => reduce

local notation "σ" => expand 2 two_ne_zero

private lemma expand_eu (k l : ℕ+) (h : (l : ℕ) = 2 * (k : ℕ) := by
    norm_num [PNat.val_ofNat]) :
    Units.map (σ : ℤ⟦X⟧ →ₐ[ℤ] ℤ⟦X⟧).toMonoidHom (e k) = e l := by
  apply Units.ext
  change σ (qEulerProduct k) = qEulerProduct l
  rw [expand_qEulerProduct 2 k two_ne_zero (Nat.ne_of_gt k.pos), h]

private lemma divide_identity {R : Type*} [CommRing R] (a d b c : Rˣ) (x : R)
    (h : (d : R) = (a : R) * (b : R) + x * (a : R) * (c : R)) :
    (↑a⁻¹ : R) = ↑(b / d) + x * ↑(c / d) := by
  apply (a * d).isUnit.mul_left_cancel
  have h₀ : (↑(a * d) : R) * ↑a⁻¹ = ↑d := by
    rw [← Units.val_mul]
    congr 1
    simp [mul_assoc]
  have h₁ : (↑(a * d) : R) * ↑(b / d) = (a : R) * b := by
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have h₂ : (↑(a * d) : R) * ↑(c / d) = (a : R) * c := by
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  linear_combination h₀ + h - h₁ - x * h₂

private noncomputable def A : ℤ⟦X⟧ˣ := e 4 ^ 2 * e 6 ^ 5 / (e 1 ^ 2 * e 2 * e 3 ^ 4 * e 12 ^ 2)

private noncomputable def B : ℤ⟦X⟧ˣ := e 2 ^ 5 * e 12 ^ 2 / (e 1 ^ 4 * e 3 ^ 2 * e 4 ^ 2 * e 6)

private lemma reciprocal : (↑(e 1 * e 3)⁻¹ : ℤ⟦X⟧) =
    σ (A : ℤ⟦X⟧) + X * σ (B : ℤ⟦X⟧) := by
  let d := e 2 ^ 4 * e 4 * e 6 ^ 4 * e 8 ^ 2 * e 12 * e 24 ^ 2
  let b := e 2 ^ 2 * e 8 ^ 4 * e 12 ^ 6
  let c := e 4 ^ 6 * e 6 ^ 2 * e 24 ^ 4
  have h : (d : ℤ⟦X⟧) = (↑(e 1 * e 3) : ℤ⟦X⟧) * (b : ℤ⟦X⟧) +
      X * (↑(e 1 * e 3) : ℤ⟦X⟧) * (c : ℤ⟦X⟧) := by
    dsimp [d, b, c]
    simp only [eu_val, PNat.val_ofNat]
    convert one_div_f1_f3_two_dissection using 1; ring
  have hA : σ (A : ℤ⟦X⟧) = ↑(b / d) := by
    change (σ : ℤ⟦X⟧ →ₐ[ℤ] ℤ⟦X⟧).toMonoidHom (A : ℤ⟦X⟧) = _
    rw [← Units.coe_map]
    congr 1
    simp only [A, b, d, map_mul, map_div, map_pow, expand_eu 1 2, expand_eu 2 4, expand_eu 3 6,
      expand_eu 4 8, expand_eu 6 12, expand_eu 12 24]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  have hB : σ (B : ℤ⟦X⟧) = ↑(c / d) := by
    change (σ : ℤ⟦X⟧ →ₐ[ℤ] ℤ⟦X⟧).toMonoidHom (B : ℤ⟦X⟧) = _
    rw [← Units.coe_map]
    congr 1
    simp only [B, c, d, map_mul, map_div, map_pow, expand_eu 1 2, expand_eu 2 4, expand_eu 3 6,
      expand_eu 4 8, expand_eu 6 12, expand_eu 12 24]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  rw [hA, hB]
  exact divide_identity (e 1 * e 3) d b c X h

private lemma euler_eighth (k l : ℕ+) (h : (l : ℕ) = 2 * (k : ℕ) := by
    norm_num [PNat.val_ofNat]) : redU 8 (e k) ^ 8 = redU 8 (e l) ^ 4 := by
  apply Units.ext
  apply PowerSeries.ext
  intro n
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  change coeff n ((r 8 (qEulerProduct k)) ^ 8) = coeff n ((r 8 (qEulerProduct l)) ^ 4)
  rw [← map_pow, ← map_pow, reduce, coeff_map, coeff_map]
  apply (ZMod.intCast_eq_intCast_iff _ _ 8).mpr
  have hp := qEulerProduct_iterated_primePower_congruence 2 3 k 1 1 Nat.prime_two k.pos
    (by decide) (by decide) (by decide) n
  norm_num only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul,
    Int.reducePow] at hp
  simpa only [mul_comm (k : ℕ), ← h, Nat.cast_ofNat] using hp

private lemma euler_square (k l : ℕ+) (h : (l : ℕ) = 2 * (k : ℕ) := by
    norm_num [PNat.val_ofNat]) : redU 2 (e k) ^ 2 = redU 2 (e l) := by
  apply Units.ext
  apply PowerSeries.ext
  intro n
  rw [Units.val_pow_eq_pow_val]
  change coeff n ((r 2 (qEulerProduct k)) ^ 2) = coeff n (r 2 (qEulerProduct l))
  rw [← map_pow, reduce, coeff_map, coeff_map]
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mpr
  have hp := qEulerProduct_iterated_primePower_congruence 2 1 k 1 1 Nat.prime_two k.pos
    (by decide) (by decide) (by decide) n
  norm_num only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul,
    Int.reducePow, pow_one] at hp
  simpa only [mul_comm (k : ℕ), ← h, Nat.cast_ofNat] using hp

private lemma lift_four (U V : ℤ⟦X⟧ˣ) (h : redU 2 U = redU 2 V) :
    (4 : (ZMod 8)⟦X⟧) * ↑(redU 8 U) = 4 * ↑(redU 8 V) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_ofNat_mul, coeff_ofNat_mul]
  change 4 * coeff n (r 8 (U : ℤ⟦X⟧)) = 4 * coeff n (r 8 (V : ℤ⟦X⟧))
  rw [reduce, coeff_map, coeff_map]
  have hc := congrArg (fun W : (ZMod 2)⟦X⟧ˣ => coeff n (W : (ZMod 2)⟦X⟧)) h
  change coeff n (r 2 (U : ℤ⟦X⟧)) = coeff n (r 2 (V : ℤ⟦X⟧)) at hc
  rw [reduce, coeff_map, coeff_map] at hc
  have hi := (ZMod.intCast_eq_intCast_iff _ _ 2).mp hc
  have hi₈ : 4 * coeff n (U : ℤ⟦X⟧) ≡ 4 * coeff n (V : ℤ⟦X⟧) [ZMOD 8] := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hi
    apply Int.modEq_iff_dvd.mpr
    refine ⟨t, ?_⟩
    linear_combination 4 * ht
  simpa only [Int.cast_mul, Int.cast_ofNat, Int.coe_castRingHom] using
    (ZMod.intCast_eq_intCast_iff _ _ 8).mpr hi₈

private noncomputable def extract {R : Type*} [CommRing R] (b : ℕ) (F : R⟦X⟧) : R⟦X⟧ :=
  mk (fun n => coeff (2 * n + b) F)

private lemma extract_even {R : Type*} [CommRing R] (U V : R⟦X⟧) :
    extract 0 (σ U + X * σ V) = U := by
  ext n
  simp only [extract, coeff_mk, Nat.add_zero, map_add, coeff_expand_mul]
  cases n with
  | zero => simp only [Nat.mul_zero, coeff_zero_X_mul, add_zero]
  | succ n =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, coeff_succ_X_mul,
      coeff_expand_of_not_dvd _ _ _ (by omega), add_zero]

private lemma extract_odd {R : Type*} [CommRing R] (U V : R⟦X⟧) :
    extract 1 (σ U + X * σ V) = V := by
  ext n
  rw [extract, coeff_mk, map_add, coeff_expand_of_not_dvd _ _ _ (by omega),
    zero_add, coeff_succ_X_mul, coeff_expand_mul]

private noncomputable def K : ℤ⟦X⟧ˣ := e 2 ^ 2 * e 3 ^ 4 / e 6 ^ 2

private lemma counts_four : mk (fun n => oddDesignatedSummandsCount (4 * n)) =
    (↑(K * A ^ 2) : ℤ⟦X⟧) + X * (↑(K * B ^ 2) : ℤ⟦X⟧) := by
  let D := e 1 ^ 2 * e 3 ^ 2 * e 12 ^ 2
  let N := e 4 ^ 2 * e 6 ^ 4
  have hG : mk (fun n => oddDesignatedSummandsCount (2 * n)) = (↑(N / D) : ℤ⟦X⟧) := by
    apply D.isUnit.mul_left_cancel
    have hh : (D : ℤ⟦X⟧) * mk (fun n => oddDesignatedSummandsCount (2 * n)) = (N : ℤ⟦X⟧) := by
      simpa only [D, N, Units.val_mul, Units.val_pow_eq_pow_val, eu_val,
        PNat.val_ofNat] using oddDesignatedSummandsCount_two_dissection.1
    rw [hh]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  have hK : σ (K : ℤ⟦X⟧) * (↑(e 1 * e 3)⁻¹ : ℤ⟦X⟧) ^ 2 = ↑(N / D) := by
    change ((σ : ℤ⟦X⟧ →ₐ[ℤ] ℤ⟦X⟧).toMonoidHom (K : ℤ⟦X⟧)) * _ = _
    rw [← Units.coe_map, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    simp only [K, N, D, map_mul, map_div, map_pow, expand_eu 2 4, expand_eu 3 6,
      expand_eu 6 12]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv, ofMul_pow]
    abel
  have hSplit : mk (fun n => oddDesignatedSummandsCount (2 * n)) =
      σ ((↑(K * A ^ 2) : ℤ⟦X⟧) + X * (↑(K * B ^ 2) : ℤ⟦X⟧)) +
        X * σ (2 * (↑(K * A * B) : ℤ⟦X⟧)) := by
    rw [hG, ← hK, reciprocal]
    simp only [map_add, map_mul, map_pow, expand_X, map_ofNat, Units.val_mul,
      Units.val_pow_eq_pow_val]
    ring
  have hh := congrArg (extract 0) hSplit
  rw [extract_even] at hh
  convert hh using 1
  ext n
  simp only [extract, coeff_mk, Nat.add_zero]
  congr 1
  omega

private lemma counts_four_mod_eight :
    r 8 (mk (fun n => oddDesignatedSummandsCount (4 * n))) =
      (↑(redU 8 (e 4 / (e 1 * e 3))) : (ZMod 8)⟦X⟧) ^ 4 +
        X * (↑(redU 8 (e 12 / e 6)) : (ZMod 8)⟦X⟧) ^ 4 := by
  have hA : K * A ^ 2 = e 4 ^ 4 * e 6 ^ 8 / (e 1 ^ 4 * e 3 ^ 4 * e 12 ^ 4) := by
    simp only [K, A]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  have hB : K * B ^ 2 = e 2 ^ 12 * e 12 ^ 4 / (e 1 ^ 8 * e 4 ^ 4 * e 6 ^ 4) := by
    simp only [K, B]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  have hA₈ : redU 8 (K * A ^ 2) = redU 8 (e 4 / (e 1 * e 3)) ^ 4 := by
    rw [hA]
    simp only [map_mul, map_div, map_pow, euler_eighth 6 12]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  have hB₈ : redU 8 (K * B ^ 2) = redU 8 (e 12 / e 6) ^ 4 := by
    rw [hB]
    simp only [map_mul, map_div, map_pow, euler_eighth 1 2]
    rw [show redU 8 (e 2) ^ 12 = redU 8 (e 2) ^ 4 * redU 8 (e 2) ^ 8 by
      rw [← pow_add], euler_eighth 2 4]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  rw [counts_four, reduce]
  simp only [map_add, map_mul, map_X]
  change (↑(redU 8 (K * A ^ 2)) : (ZMod 8)⟦X⟧) + X * (↑(redU 8 (K * B ^ 2)) : (ZMod 8)⟦X⟧) = _
  rw [hA₈, hB₈, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

private lemma reduced_expand (m : ℕ) (U V : ℤ⟦X⟧ˣ)
    (h : Units.map (σ : ℤ⟦X⟧ →ₐ[ℤ] ℤ⟦X⟧).toMonoidHom U = V) :
    σ (redU m U : (ZMod m)⟦X⟧) = (redU m V : (ZMod m)⟦X⟧) := by
  change σ (r m (U : ℤ⟦X⟧)) = r m (V : ℤ⟦X⟧)
  rw [reduce, ← map_expand]
  congr 1
  have hv := congrArg Units.val h
  change σ (U : ℤ⟦X⟧) = (V : ℤ⟦X⟧) at hv
  exact hv

private lemma extract_counts (a b : ℕ) :
    extract 1 (r 8 (mk (fun n => oddDesignatedSummandsCount (a * n + b)))) =
      r 8 (mk (fun n => oddDesignatedSummandsCount ((2 * a) * n + (a + b)))) := by
  apply PowerSeries.ext
  intro n
  simp only [extract, coeff_mk, reduce, coeff_map]
  congr 2
  ring

private noncomputable def C : ℤ⟦X⟧ˣ := e 2 ^ 4

private noncomputable def J : ℤ⟦X⟧ˣ := e 6 / e 3

private noncomputable def U : ℤ⟦X⟧ˣ := C * A ^ 3 * B

private noncomputable def V : ℤ⟦X⟧ˣ := C * A * B ^ 3

private lemma counts_eight_add_four :
    r 8 (mk (fun n => oddDesignatedSummandsCount (8 * n + 4))) =
      4 * (redU 8 U : (ZMod 8)⟦X⟧) + 4 * X * (redU 8 V : (ZMod 8)⟦X⟧) +
        (redU 8 J : (ZMod 8)⟦X⟧) ^ 4 := by
  have hR := congrArg (r 8) reciprocal
  rw [reduce] at hR
  simp only [map_add, map_mul, map_X, map_expand] at hR
  change (redU 8 (e 1 * e 3)⁻¹ : (ZMod 8)⟦X⟧) =
    σ (redU 8 A : (ZMod 8)⟦X⟧) + X * σ (redU 8 B : (ZMod 8)⟦X⟧) at hR
  have hH : (redU 8 (e 4 / (e 1 * e 3)) : (ZMod 8)⟦X⟧) ^ 4 =
      σ (redU 8 C : (ZMod 8)⟦X⟧) *
        (σ (redU 8 A : (ZMod 8)⟦X⟧) + X * σ (redU 8 B : (ZMod 8)⟦X⟧)) ^ 4 := by
    rw [← hR]
    have hC : σ (redU 8 C : (ZMod 8)⟦X⟧) =
        (redU 8 (e 4) : (ZMod 8)⟦X⟧) ^ 4 := by
      simp only [C, map_pow, Units.val_pow_eq_pow_val]
      rw [reduced_expand 8 (e 2) (e 4) (expand_eu 2 4)]
    rw [hC]
    simp only [div_eq_mul_inv, map_mul, map_inv, Units.val_mul, mul_pow]
  have hJ : σ (redU 8 J : (ZMod 8)⟦X⟧) = (redU 8 (e 12 / e 6) : (ZMod 8)⟦X⟧) := by
    apply reduced_expand
    simp only [J, map_div, expand_eu 6 12, expand_eu 3 6]
  have hSplit : r 8 (mk (fun n => oddDesignatedSummandsCount (4 * n))) =
      σ ((redU 8 (C * A ^ 4) : (ZMod 8)⟦X⟧) +
        6 * X * (redU 8 (C * A ^ 2 * B ^ 2) : (ZMod 8)⟦X⟧) +
        X ^ 2 * (redU 8 (C * B ^ 4) : (ZMod 8)⟦X⟧)) +
      X * σ (4 * (redU 8 U : (ZMod 8)⟦X⟧) +
        4 * X * (redU 8 V : (ZMod 8)⟦X⟧) + (redU 8 J : (ZMod 8)⟦X⟧) ^ 4) := by
    rw [counts_four_mod_eight, hH, ← hJ]
    simp only [U, V, map_add, map_mul, map_pow, map_ofNat, expand_X,
      Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  have hh := congrArg (extract 1) hSplit
  rw [extract_odd] at hh
  have hSource : extract 1 (r 8 (mk (fun n => oddDesignatedSummandsCount (4 * n)))) =
      r 8 (mk (fun n => oddDesignatedSummandsCount (8 * n + 4))) := by
    simpa only [Nat.add_zero, Nat.reduceMul] using extract_counts 4 0
  rw [hSource] at hh
  exact hh

private lemma U_mod_two : redU 2 U = redU 2 (e 2 ^ 9 / e 6) := by
  simp only [U, C, A, B, map_mul, map_div, map_pow]
  simp only [← euler_square 6 12, ← euler_square 3 6, ← euler_square 2 4,
    ← euler_square 1 2]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_pow]
  abel

private lemma V_mod_two : redU 2 V = redU 2 (e 2 ^ 3 * e 6 ^ 5) := by
  simp only [V, C, A, B, map_mul, map_div, map_pow]
  simp only [← euler_square 6 12, ← euler_square 3 6, ← euler_square 2 4,
    ← euler_square 1 2]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_pow]
  abel

private noncomputable def P : ℤ⟦X⟧ˣ := e 6 ^ 14 / (e 3 ^ 10 * e 12 ^ 4)

private noncomputable def Q : ℤ⟦X⟧ˣ := e 6 ^ 2 * e 12 ^ 4 / e 3 ^ 6

private lemma J_dissection : (J : ℤ⟦X⟧) ^ 4 = σ (P : ℤ⟦X⟧) +
    4 * X ^ 3 * σ (Q : ℤ⟦X⟧) := by
  let a := e 3 ^ 4 / e 6 ^ 4
  let d := e 6 ^ 14 * e 24 ^ 4
  let b := e 6 ^ 4 * e 12 ^ 14
  let c := e 6 ^ 8 * e 12 ^ 2 * e 24 ^ 8
  have hR := congrArg (expand 3 (by decide) (R := ℤ))
    one_div_f1_pow_four_eight_twelve_two_dissection.1
  simp (disch := decide) only [map_mul, map_add, map_pow, map_ofNat, expand_X,
    expand_qEulerProduct, Nat.reduceMul] at hR
  have hab : a * b = e 3 ^ 4 * e 12 ^ 14 := by
    simp only [a, b]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  have hac : a * c = e 3 ^ 4 * e 6 ^ 4 * e 12 ^ 2 * e 24 ^ 8 := by
    simp only [a, c]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  have h : (d : ℤ⟦X⟧) = (a : ℤ⟦X⟧) * (b : ℤ⟦X⟧) +
      (4 * X ^ 3) * (a : ℤ⟦X⟧) * (c : ℤ⟦X⟧) := by
    rw [← Units.val_mul a b]
    have ht : (4 * X ^ 3) * (a : ℤ⟦X⟧) * (c : ℤ⟦X⟧) =
        4 * X ^ 3 * (↑(a * c) : ℤ⟦X⟧) := by rw [Units.val_mul a c]; ring
    rw [ht, hab, hac]
    simp only [d, Units.val_mul, Units.val_pow_eq_pow_val, eu_val, PNat.val_ofNat]
    convert hR using 1; ring
  have ha : a⁻¹ = J ^ 4 := by
    simp only [a, J]
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_inv, ofMul_pow]
    abel
  have hb : Units.map (σ : ℤ⟦X⟧ →ₐ[ℤ] ℤ⟦X⟧).toMonoidHom P = b / d := by
    simp only [P, b, d, map_mul, map_div, map_pow, expand_eu 6 12,
      expand_eu 3 6, expand_eu 12 24]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  have hc : Units.map (σ : ℤ⟦X⟧ →ₐ[ℤ] ℤ⟦X⟧).toMonoidHom Q = c / d := by
    simp only [Q, c, d, map_mul, map_div, map_pow, expand_eu 6 12,
      expand_eu 3 6, expand_eu 12 24]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  have hd := divide_identity a d b c (4 * X ^ 3) h
  rw [ha, Units.val_pow_eq_pow_val] at hd
  rw [← hb, ← hc, Units.coe_map, Units.coe_map] at hd
  change (J : ℤ⟦X⟧) ^ 4 = σ (P : ℤ⟦X⟧) + 4 * X ^ 3 * σ (Q : ℤ⟦X⟧) at hd
  exact hd

private lemma counts_sixteen_add_twelve :
    r 8 (mk (fun n => oddDesignatedSummandsCount (16 * n + 12))) =
      4 * (redU 8 (e 1 ^ 3 * e 3 ^ 5) : (ZMod 8)⟦X⟧) +
        4 * X * (redU 8 Q : (ZMod 8)⟦X⟧) := by
  have hU := lift_four U (e 2 ^ 9 / e 6) U_mod_two
  have hV := lift_four V (e 2 ^ 3 * e 6 ^ 5) V_mod_two
  have hUe : σ (redU 8 (e 1 ^ 9 / e 3) : (ZMod 8)⟦X⟧) =
      (redU 8 (e 2 ^ 9 / e 6) : (ZMod 8)⟦X⟧) := by
    apply reduced_expand
    simp only [map_div, map_pow, expand_eu 1 2, expand_eu 3 6]
  have hVe : σ (redU 8 (e 1 ^ 3 * e 3 ^ 5) : (ZMod 8)⟦X⟧) =
      (redU 8 (e 2 ^ 3 * e 6 ^ 5) : (ZMod 8)⟦X⟧) := by
    apply reduced_expand
    simp only [map_mul, map_pow, expand_eu 1 2, expand_eu 3 6]
  have hSplit : r 8 (mk (fun n => oddDesignatedSummandsCount (8 * n + 4))) =
      σ (4 * (redU 8 (e 1 ^ 9 / e 3) : (ZMod 8)⟦X⟧) +
        (redU 8 P : (ZMod 8)⟦X⟧)) +
      X * σ (4 * (redU 8 (e 1 ^ 3 * e 3 ^ 5) : (ZMod 8)⟦X⟧) +
        4 * X * (redU 8 Q : (ZMod 8)⟦X⟧)) := by
    rw [counts_eight_add_four]
    change 4 * (redU 8 U : (ZMod 8)⟦X⟧) + 4 * X * (redU 8 V : (ZMod 8)⟦X⟧) +
      (r 8 (J : ℤ⟦X⟧)) ^ 4 = _
    rw [← map_pow, J_dissection, reduce]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_X, map_expand]
    change 4 * (redU 8 U : (ZMod 8)⟦X⟧) + 4 * X * (redU 8 V : (ZMod 8)⟦X⟧) +
      (σ (redU 8 P : (ZMod 8)⟦X⟧) +
        4 * X ^ 3 * σ (redU 8 Q : (ZMod 8)⟦X⟧)) = _
    simp only [expand_X]
    rw [show 4 * X * (redU 8 V : (ZMod 8)⟦X⟧) =
      X * (4 * (redU 8 V : (ZMod 8)⟦X⟧)) by ring, hU, hV, ← hUe, ← hVe]
    simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  have hh := congrArg (extract 1) hSplit
  rw [extract_odd, extract_counts] at hh
  simpa only [Nat.reduceMul, Nat.reduceAdd] using hh

private noncomputable def W : ℤ⟦X⟧ˣ := e 1 * e 2 * e 3 * e 6 ^ 2

private noncomputable def R : ℤ⟦X⟧ˣ := e 1 ^ 2 * e 3 * e 4 ^ 2 * e 6 ^ 4 / (e 2 ^ 2 * e 12 ^ 2)

private noncomputable def Z : ℤ⟦X⟧ˣ := e 2 ^ 4 * e 3 ^ 3 * e 12 ^ 2 / (e 4 ^ 2 * e 6 ^ 2)

private lemma W_dissection : (W : ℤ⟦X⟧) = σ (R : ℤ⟦X⟧) - X * σ (Z : ℤ⟦X⟧) := by
  let a := e 1 * e 3
  let d := e 2 * e 4 ^ 2 * e 6 * e 8 ^ 2 * e 12 ^ 2 * e 24 ^ 2
  let b := e 2 ^ 2 * e 8 ^ 4 * e 12 ^ 6
  let c := e 4 ^ 6 * e 6 ^ 2 * e 24 ^ 4
  let T := e 2 * e 6 ^ 2
  have h : (d : ℤ⟦X⟧) * (a : ℤ⟦X⟧) = (b : ℤ⟦X⟧) - X * (c : ℤ⟦X⟧) := by
    simp only [a, b, c, d, Units.val_mul, Units.val_pow_eq_pow_val, eu_val, PNat.val_ofNat]
    convert f1_mul_f3_two_dissection using 1 <;> ring
  have hf : (a : ℤ⟦X⟧) = (↑(b / d) : ℤ⟦X⟧) - X * (↑(c / d) : ℤ⟦X⟧) := by
    apply d.isUnit.mul_left_cancel
    have h₀ : (d : ℤ⟦X⟧) * (↑(b / d) : ℤ⟦X⟧) = b := by
      rw [← Units.val_mul]
      congr 1
      simp [div_eq_mul_inv, mul_comm, mul_left_comm]
    have h₁ : (d : ℤ⟦X⟧) * (↑(c / d) : ℤ⟦X⟧) = c := by
      rw [← Units.val_mul]
      congr 1
      simp [div_eq_mul_inv]
    linear_combination h - h₀ + X * h₁
  have hW : W = T * a := by
    simp only [W, T, a]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow]
    abel
  have hR : Units.map (σ : ℤ⟦X⟧ →ₐ[ℤ] ℤ⟦X⟧).toMonoidHom R = T * b / d := by
    simp only [R, T, b, d, map_mul, map_div, map_pow, expand_eu 1 2, expand_eu 2 4,
      expand_eu 3 6, expand_eu 4 8, expand_eu 6 12, expand_eu 12 24]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  have hZ : Units.map (σ : ℤ⟦X⟧ →ₐ[ℤ] ℤ⟦X⟧).toMonoidHom Z = T * c / d := by
    simp only [Z, T, c, d, map_mul, map_div, map_pow, expand_eu 2 4,
      expand_eu 3 6, expand_eu 4 8, expand_eu 6 12, expand_eu 12 24]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  have hr := congrArg Units.val hR
  have hz := congrArg Units.val hZ
  change σ (R : ℤ⟦X⟧) = (↑(T * b / d) : ℤ⟦X⟧) at hr
  change σ (Z : ℤ⟦X⟧) = (↑(T * c / d) : ℤ⟦X⟧) at hz
  rw [hr, hz, hW, Units.val_mul, hf]
  have hb : (T : ℤ⟦X⟧) * (↑(b / d) : ℤ⟦X⟧) = ↑(T * b / d) := by
    simp only [div_eq_mul_inv, Units.val_mul, mul_assoc]
  have hc : (T : ℤ⟦X⟧) * (↑(c / d) : ℤ⟦X⟧) = ↑(T * c / d) := by
    simp only [div_eq_mul_inv, Units.val_mul, mul_assoc]
  linear_combination hb - X * hc

private lemma W_mod_two : redU 2 (e 1 ^ 3 * e 3 ^ 5) = redU 2 W := by
  simp only [W, map_mul, map_pow, ← euler_square 1 2, ← euler_square 3 6]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_pow]
  abel

private lemma Q_mod_two : redU 2 Q = redU 2 (e 6 ^ 7) := by
  simp only [Q, map_mul, map_div, map_pow, ← euler_square 6 12, ← euler_square 3 6]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_pow]
  abel

private lemma Z_mod_two : redU 2 Z = redU 2 (e 3 ^ 7) := by
  simp only [Z, map_mul, map_div, map_pow, ← euler_square 6 12, ← euler_square 3 6,
    ← euler_square 2 4, ← euler_square 1 2]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_pow]
  abel

private lemma counts_thirtyTwo_add_twentyEight_zero :
    r 8 (mk (fun n => oddDesignatedSummandsCount (32 * n + 28))) = 0 := by
  have hW := lift_four (e 1 ^ 3 * e 3 ^ 5) W W_mod_two
  have hQ := lift_four Q (e 6 ^ 7) Q_mod_two
  have hZ := lift_four Z (e 3 ^ 7) Z_mod_two
  have hWe := congrArg (r 8) W_dissection
  rw [reduce] at hWe
  simp only [map_sub, map_mul, map_X, map_expand] at hWe
  change (redU 8 W : (ZMod 8)⟦X⟧) = σ (redU 8 R : (ZMod 8)⟦X⟧) -
    X * σ (redU 8 Z : (ZMod 8)⟦X⟧) at hWe
  have hSix : σ (redU 8 (e 3 ^ 7) : (ZMod 8)⟦X⟧) =
      (redU 8 (e 6 ^ 7) : (ZMod 8)⟦X⟧) := by
    apply reduced_expand
    simp only [map_pow, expand_eu 3 6]
  have hSplit : r 8 (mk (fun n => oddDesignatedSummandsCount (16 * n + 12))) =
      σ (4 * (redU 8 R : (ZMod 8)⟦X⟧)) +
        X * σ (-(4 * (redU 8 Z : (ZMod 8)⟦X⟧)) +
          4 * (redU 8 (e 3 ^ 7) : (ZMod 8)⟦X⟧)) := by
    rw [counts_sixteen_add_twelve, hW]
    rw [show 4 * X * (redU 8 Q : (ZMod 8)⟦X⟧) =
      X * (4 * (redU 8 Q : (ZMod 8)⟦X⟧)) by ring, hQ, hWe, ← hSix]
    simp only [map_add, map_neg, map_mul, map_ofNat]
    ring
  have hh := congrArg (extract 1) hSplit
  rw [extract_odd, extract_counts] at hh
  simpa only [Nat.reduceMul, Nat.reduceAdd, hZ, neg_add_cancel] using hh
/-- **$\mathrm{PD}_2(32n + 28)$ is divisible by 8.** Write $\mathrm{PD}_2(m)$ for the number of
partitions of $m$ with designated summands in which every part is odd. For every natural number $n$,
$\mathrm{PD}_2(32n + 28) \equiv 0 \pmod 8$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 11
(`integers-2024-A16-thm-11`). -/
public theorem oddDesignatedSummandsCount_thirtyTwo_mul_add_twentyEight (n : ℕ) :
    oddDesignatedSummandsCount (32 * n + 28) ≡ 0 [ZMOD 8] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
  have h := congrArg (coeff n) counts_thirtyTwo_add_twentyEight_zero
  simpa only [reduce, coeff_map, coeff_mk, map_zero, Int.coe_castRingHom, Int.cast_zero] using h

end MetaMathlibExt
