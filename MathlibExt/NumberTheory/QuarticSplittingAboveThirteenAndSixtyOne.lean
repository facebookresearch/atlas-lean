/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib

/-! # Quartic splitting above a pair of mutually square primes -/

namespace MetaMathlibExt

open Polynomial Finset

set_option maxRecDepth 32768

private theorem factors {K : Type*} [Field K] (a : K) (ha : a ^ 2 = 13)
    (h : ∀ x : K, (x ^ 2 - 23) ^ 2 - 468 ≠ 0) :
    let f : K[X] := (X ^ 2 - 23) ^ 2 - 468
    let g : K[X] := X ^ 2 - C (23 + 6 * a)
    let k : K[X] := X ^ 2 - C (23 - 6 * a)
    f = g * k ∧ g.natDegree = 2 ∧ k.natDegree = 2 ∧ Irreducible g ∧ Irreducible k := by
  intro f g k
  have aa : (C a : K[X]) ^ 2 = 13 := by
    calc (C a : K[X]) ^ 2 = C (a ^ 2) := (map_pow C a 2).symm
      _ = C (13 : K) := congrArg C ha
      _ = 13 := map_ofNat C 13
  have eq : f = g * k := by
    dsimp [f, g, k]; rw [map_add, map_sub, map_mul, map_ofNat C 23, map_ofNat C 6]
    linear_combination 36 * aa
  have deg (c : K) : (X ^ 2 - C c).natDegree = 2 := natDegree_X_pow_sub_C c
  have nr (x : K) : f.eval x ≠ 0 := by
    simpa only [f, eval_sub, eval_pow, eval_X, eval_ofNat] using h x
  have rule (u v : K[X]) (hu : u.natDegree = 2) (huv : f = u * v) : Irreducible u := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · simp [hu]
    · intro x hx; apply nr x; simp [huv, hx.eq_zero]
  exact ⟨eq, deg _, deg _, rule g k (deg _) eq, rule k g (deg _) (eq.trans (mul_comm _ _))⟩

private abbrev Fp (n : ℕ) := ZMod (n + 1)
private def rootsC (n : ℕ) : Finset (Fp n) :=
  univ.filter fun x ↦ (x ^ 2 - 23) ^ 2 - 468 = 0
private def has (p a : ℕ) : Bool := (List.range p).any fun x ↦ x * x % p == a % p
private def eligible (p : ℕ) : Bool :=
  decide (p.Prime ∧ p % 4 = 1 ∧ p ≠ 13 ∧ p ≠ 61) && has p 13 && has p 61

private theorem hasIff (p a : ℕ) [NeZero p] : has p a = true ↔ IsSquare (a : ZMod p) := by
  rw [isSquare_iff_exists_sq]
  constructor
  · intro h; obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h
    have h' : x * x % p = a % p := beq_iff_eq.mp hx
    refine ⟨x, ?_⟩
    apply ZMod.val_injective
    simpa [sq, ← Nat.cast_mul, ZMod.val_natCast] using h'.symm
  · rintro ⟨x, hx⟩; apply List.any_eq_true.mpr; refine ⟨x.val, List.mem_range.mpr x.val_lt, ?_⟩
    apply beq_iff_eq.mpr
    simpa only [sq, ZMod.val_mul, ZMod.val_natCast] using congrArg ZMod.val hx.symm

private def fastEl (p : ℕ) : Bool :=
  decide (p.Prime ∧ p % 4 = 1 ∧ p ≠ 13 ∧ p ≠ 61) && has 13 p && has 61 p

private theorem elEq (p : ℕ) : eligible p = fastEl p := by
  by_cases h : p.Prime ∧ p % 4 = 1 ∧ p ≠ 13 ∧ p ≠ 61
  · let : Fact p.Prime := ⟨h.1⟩
    let : Fact (Nat.Prime 13) := ⟨by decide⟩
    let : Fact (Nat.Prime 61) := ⟨by decide⟩
    have u : has p 13 = has 13 p := Bool.eq_iff_iff.mpr <| (hasIff p 13).trans <|
      (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h.2.1 (by decide : 13 ≠ 2)).trans
        (hasIff 13 p).symm
    have v : has p 61 = has 61 p := Bool.eq_iff_iff.mpr <| (hasIff p 61).trans <|
      (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h.2.1 (by decide : 61 ≠ 2)).trans
        (hasIff 61 p).symm
    simp only [eligible, fastEl, u, v]
  · simp [eligible, fastEl, h]

private theorem reduce13 (p : ℕ) : has 13 p = (5659 : ℕ).testBit (p % 13) := by
  have h : ∀ i : Fin 13, has 13 i = (5659 : ℕ).testBit i.val := by decide +kernel
  simpa [has] using h ⟨p % 13, by omega⟩

private theorem reduce61 (p : ℕ) : has 61 p = (1662926210933060155 : ℕ).testBit (p % 61) := by
  have h : ∀ i : Fin 61, has 61 i = (1662926210933060155 : ℕ).testBit i.val := by decide +kernel
  simpa [has] using h ⟨p % 61, by omega⟩

private def firstPass (p : ℕ) : Bool :=
  decide (p % 4 = 1 ∧ p ≠ 13 ∧ p ≠ 61) &&
    (5659 : ℕ).testBit (p % 13) && (1662926210933060155 : ℕ).testBit (p % 61) && decide p.Prime

private theorem passEq (p : ℕ) : eligible p = firstPass p := by
  rw [elEq]; unfold fastEl firstPass; rw [reduce13, reduce61]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  tauto

private def cases : List ℕ := [
    112, 256, 268, 568, 600, 756, 796, 808, 828, 856, 880, 936,
    1048, 1092, 1116, 1192, 1276, 1296, 1300, 1360, 1380, 1612, 1692, 1732,
    1932, 1948, 1992, 2028, 2088, 2236, 2356, 2392, 2440, 2520, 2548, 2556,
    2608, 2728, 2832, 2908, 3040, 3168, 3180, 3220, 3252, 3388, 3456, 3460,
    3532, 3612, 3700, 3708, 3768, 3796, 3820, 3876, 3916, 3928]
private def splitAt : List ℕ := [
    756, 796, 808, 1116, 1360, 1380, 1612, 1732, 1948, 1992, 2088, 2236,
    2392, 2440, 2520, 2608, 2728, 3040, 3168, 3388, 3456, 3532, 3700, 3708]

private def rootOf (n : ℕ) : ℕ :=
  if n = 112 then 37 else
  if n = 256 then 28 else
  if n = 268 then 33 else
  if n = 568 then 124 else
  if n = 600 then 85 else
  if n = 756 then 132 else
  if n = 796 then 356 else
  if n = 808 then 57 else
  if n = 828 then 50 else
  if n = 856 then 192 else
  if n = 880 then 212 else
  if n = 936 then 386 else
  if n = 1048 then 466 else
  if n = 1092 then 342 else
  if n = 1116 then 58 else
  if n = 1192 then 453 else
  if n = 1276 then 62 else
  if n = 1296 then 297 else
  if n = 1300 then 125 else
  if n = 1360 then 64 else
  if n = 1380 then 223 else
  if n = 1612 then 241 else
  if n = 1692 then 592 else
  if n = 1732 then 260 else
  if n = 1932 then 314 else
  if n = 1948 then 579 else
  if n = 1992 then 232 else
  if n = 2028 then 568 else
  if n = 2088 then 475 else
  if n = 2236 then 82 else
  if n = 2356 then 960 else
  if n = 2392 then 611 else
  if n = 2440 then 324 else
  if n = 2520 then 874 else
  if n = 2548 then 1249 else
  if n = 2556 then 417 else
  if n = 2608 then 1105 else
  if n = 2728 then 181 else
  if n = 2832 then 980 else
  if n = 2908 then 776 else
  if n = 3040 then 746 else
  if n = 3168 then 270 else
  if n = 3180 then 937 else
  if n = 3220 then 576 else
  if n = 3252 then 532 else
  if n = 3388 then 605 else
  if n = 3456 then 282 else
  if n = 3460 then 353 else
  if n = 3532 then 1499 else
  if n = 3612 then 1487 else
  if n = 3700 then 1505 else
  if n = 3708 then 211 else
  if n = 3768 then 1661 else
  if n = 3796 then 1806 else
  if n = 3820 then 1076 else
  if n = 3876 then 1334 else
  if n = 3916 then 1927 else
  if n = 3928 then 1482 else
  0

private def candidates := (List.range 4000).filter fun n ↦ eligible (n + 1)
private def seg (a : ℕ) := (List.range' a 100).filter fun n ↦ firstPass (n + 1)

private theorem fSeg0 : seg 0 = [] := by decide +kernel
private theorem fSeg1 : seg 100 = [112] := by decide +kernel
private theorem fSeg2 : seg 200 = [256, 268] := by decide +kernel
private theorem fSeg3 : seg 300 = [] := by decide +kernel
private theorem fSeg4 : seg 400 = [] := by decide +kernel
private theorem fSeg5 : seg 500 = [568] := by decide +kernel
private theorem fSeg6 : seg 600 = [600] := by decide +kernel
private theorem fSeg7 : seg 700 = [756, 796] := by decide +kernel
private theorem fSeg8 : seg 800 = [808, 828, 856, 880] := by decide +kernel
private theorem fSeg9 : seg 900 = [936] := by decide +kernel
private theorem fSeg10 : seg 1000 = [1048, 1092] := by decide +kernel
private theorem fSeg11 : seg 1100 = [1116, 1192] := by decide +kernel
private theorem fSeg12 : seg 1200 = [1276, 1296] := by decide +kernel
private theorem fSeg13 : seg 1300 = [1300, 1360, 1380] := by decide +kernel
private theorem fSeg14 : seg 1400 = [] := by decide +kernel
private theorem fSeg15 : seg 1500 = [] := by decide +kernel
private theorem fSeg16 : seg 1600 = [1612, 1692] := by decide +kernel
private theorem fSeg17 : seg 1700 = [1732] := by decide +kernel
private theorem fSeg18 : seg 1800 = [] := by decide +kernel
private theorem fSeg19 : seg 1900 = [1932, 1948, 1992] := by decide +kernel
private theorem fSeg20 : seg 2000 = [2028, 2088] := by decide +kernel
private theorem fSeg21 : seg 2100 = [] := by decide +kernel
private theorem fSeg22 : seg 2200 = [2236] := by decide +kernel
private theorem fSeg23 : seg 2300 = [2356, 2392] := by decide +kernel
private theorem fSeg24 : seg 2400 = [2440] := by decide +kernel
private theorem fSeg25 : seg 2500 = [2520, 2548, 2556] := by decide +kernel
private theorem fSeg26 : seg 2600 = [2608] := by decide +kernel
private theorem fSeg27 : seg 2700 = [2728] := by decide +kernel
private theorem fSeg28 : seg 2800 = [2832] := by decide +kernel
private theorem fSeg29 : seg 2900 = [2908] := by decide +kernel
private theorem fSeg30 : seg 3000 = [3040] := by decide +kernel
private theorem fSeg31 : seg 3100 = [3168, 3180] := by decide +kernel
private theorem fSeg32 : seg 3200 = [3220, 3252] := by decide +kernel
private theorem fSeg33 : seg 3300 = [3388] := by decide +kernel
private theorem fSeg34 : seg 3400 = [3456, 3460] := by decide +kernel
private theorem fSeg35 : seg 3500 = [3532] := by decide +kernel
private theorem fSeg36 : seg 3600 = [3612] := by decide +kernel
private theorem fSeg37 : seg 3700 = [3700, 3708, 3768, 3796] := by decide +kernel
private theorem fSeg38 : seg 3800 = [3820, 3876] := by decide +kernel
private theorem fSeg39 : seg 3900 = [3916, 3928] := by decide +kernel

private theorem candEq : candidates = cases := by
  have h : List.range 4000 =
    List.range' 0 100 ++ List.range' 100 100 ++ List.range' 200 100 ++
    List.range' 300 100 ++ List.range' 400 100 ++ List.range' 500 100 ++
    List.range' 600 100 ++ List.range' 700 100 ++ List.range' 800 100 ++
    List.range' 900 100 ++ List.range' 1000 100 ++ List.range' 1100 100 ++
    List.range' 1200 100 ++ List.range' 1300 100 ++ List.range' 1400 100 ++
    List.range' 1500 100 ++ List.range' 1600 100 ++ List.range' 1700 100 ++
    List.range' 1800 100 ++ List.range' 1900 100 ++ List.range' 2000 100 ++
    List.range' 2100 100 ++ List.range' 2200 100 ++ List.range' 2300 100 ++
    List.range' 2400 100 ++ List.range' 2500 100 ++ List.range' 2600 100 ++
    List.range' 2700 100 ++ List.range' 2800 100 ++ List.range' 2900 100 ++
    List.range' 3000 100 ++ List.range' 3100 100 ++ List.range' 3200 100 ++
    List.range' 3300 100 ++ List.range' 3400 100 ++ List.range' 3500 100 ++
    List.range' 3600 100 ++ List.range' 3700 100 ++ List.range' 3800 100 ++
    List.range' 3900 100 := by
    rw [List.range_eq_range']
    rw [List.range'_append_1 (s := 0) (m := 100) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 200) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 300) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 400) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 500) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 600) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 700) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 800) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 900) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 1000) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 1100) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 1200) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 1300) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 1400) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 1500) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 1600) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 1700) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 1800) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 1900) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 2000) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 2100) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 2200) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 2300) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 2400) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 2500) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 2600) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 2700) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 2800) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 2900) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 3000) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 3100) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 3200) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 3300) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 3400) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 3500) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 3600) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 3700) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 3800) (n := 100)]
    rw [List.range'_append_1 (s := 0) (m := 3900) (n := 100)]
  unfold candidates; simp only [passEq]; rw [h]
  simp only [List.filter_append]
  change seg 0 ++ seg 100 ++ seg 200 ++ seg 300 ++ seg 400 ++ seg 500 ++ seg 600 ++
    seg 700 ++ seg 800 ++ seg 900 ++ seg 1000 ++ seg 1100 ++ seg 1200 ++ seg 1300 ++
    seg 1400 ++ seg 1500 ++ seg 1600 ++ seg 1700 ++ seg 1800 ++ seg 1900 ++ seg 2000 ++
    seg 2100 ++ seg 2200 ++ seg 2300 ++ seg 2400 ++ seg 2500 ++ seg 2600 ++ seg 2700 ++
    seg 2800 ++ seg 2900 ++ seg 3000 ++ seg 3100 ++ seg 3200 ++ seg 3300 ++ seg 3400 ++
    seg 3500 ++ seg 3600 ++ seg 3700 ++ seg 3800 ++ seg 3900 = cases
  simp only [
    fSeg0, fSeg1, fSeg2, fSeg3, fSeg4, fSeg5, fSeg6, fSeg7,
    fSeg8, fSeg9, fSeg10, fSeg11, fSeg12, fSeg13, fSeg14, fSeg15,
    fSeg16, fSeg17, fSeg18, fSeg19, fSeg20, fSeg21, fSeg22, fSeg23,
    fSeg24, fSeg25, fSeg26, fSeg27, fSeg28, fSeg29, fSeg30, fSeg31,
    fSeg32, fSeg33, fSeg34, fSeg35, fSeg36, fSeg37, fSeg38, fSeg39]
  rfl

private def bRoot : ℕ → ℕ
  | 756 => 315
  | 796 => 314
  | 808 => 272
  | 1116 => 533
  | 1360 => 611
  | 1380 => 182
  | 1612 => 89
  | 1732 => 593
  | 1948 => 644
  | 1992 => 934
  | 2088 => 28
  | 2236 => 223
  | 2392 => 36
  | 2440 => 1121
  | 2520 => 15
  | 2608 => 1089
  | 2728 => 843
  | 3040 => 935
  | 3168 => 1101
  | 3388 => 1176
  | 3456 => 216
  | 3532 => 1667
  | 3700 => 857
  | 3708 => 556
  | _ => 0

private def cRoot : ℕ → ℕ
  | 756 => 110
  | 796 => 287
  | 808 => 179
  | 1116 => 492
  | 1360 => 583
  | 1380 => 519
  | 1612 => 472
  | 1732 => 14
  | 1948 => 620
  | 1992 => 963
  | 2088 => 192
  | 2236 => 1109
  | 2392 => 77
  | 2440 => 939
  | 2520 => 194
  | 2608 => 818
  | 2728 => 1209
  | 3040 => 642
  | 3168 => 261
  | 3388 => 1380
  | 3456 => 1677
  | 3532 => 1652
  | 3700 => 130
  | 3708 => 1734
  | _ => 0

private theorem rootIff {K : Type*} [Field K] (x a : K) (ha : a ^ 2 = 13) :
    (x ^ 2 - 23) ^ 2 - 468 = 0 ↔ x ^ 2 = 23 + 6 * a ∨ x ^ 2 = 23 - 6 * a := by
  rw [show (x ^ 2 - 23) ^ 2 - 468 = (x ^ 2 - (23 + 6 * a)) * (x ^ 2 - (23 - 6 * a)) by
    linear_combination 36 * ha, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private def plusD (n : ℕ) : Fp n := 23 + 6 * (rootOf n : Fp n)
private def minusD (n : ℕ) : Fp n := 23 - 6 * (rootOf n : Fp n)

private def packet (n : ℕ) : Prop :=
  let b := (bRoot n : Fp n)
  let c := (cRoot n : Fp n)
  (rootOf n : Fp n) ^ 2 = 13 ∧
    (if n ∈ splitAt then b ^ 2 = plusD n ∧ c ^ 2 = minusD n ∧
      ({b, -b, c, -c} : Finset (Fp n)).card = 4
    else plusD n ≠ 0 ∧ minusD n ≠ 0 ∧ plusD n ^ ((n + 1) / 2) ≠ 1 ∧
      minusD n ^ ((n + 1) / 2) ≠ 1)
private instance instPacket (n : ℕ) : Decidable (packet n) := by
  unfold packet; split_ifs <;> infer_instance

private theorem packet_sound (n : ℕ) [Fact (n + 1).Prime] (h : packet n) :
    (rootOf n : Fp n) ^ 2 = 13 ∧ (rootsC n).card = if n ∈ splitAt then 4 else 0 := by
  obtain ⟨ha, hs⟩ := h
  refine ⟨ha, ?_⟩; split_ifs with hm
  · rw [ite_eq_left hm] at hs
    obtain ⟨hb, hc, hn⟩ := hs
    rw [← hn]; apply congrArg Finset.card; ext x
    unfold plusD at hb; unfold minusD at hc
    simp only [rootsC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, rootIff x (rootOf n) ha, ← hb, ← hc,
      sq_eq_sq_iff_eq_or_eq_neg, or_assoc]
  · rw [ite_eq_right hm] at hs
    obtain ⟨hb, hc, hu, hv⟩ := hs
    apply Finset.card_eq_zero.mpr; apply Finset.filter_eq_empty_iff.mpr
    intro x _ hz; rcases (rootIff x (rootOf n) ha).mp hz with h | h
    · exact hu ((ZMod.euler_criterion _ hb).mp ((isSquare_iff_exists_sq _).mpr ⟨x, h.symm⟩))
    · exact hv ((ZMod.euler_criterion _ hc).mp ((isSquare_iff_exists_sq _).mpr ⟨x, h.symm⟩))

private theorem chunk0 :
    ([112, 256, 268, 568, 600] : List ℕ).all (fun n ↦ decide (packet n)) = true :=
  by decide +kernel
private theorem chunk5 :
    ([756, 796, 808, 828, 856] : List ℕ).all (fun n ↦ decide (packet n)) = true :=
  by decide +kernel
private theorem chunk10 :
    ([880, 936, 1048, 1092, 1116] : List ℕ).all (fun n ↦ decide (packet n)) = true :=
  by decide +kernel
private theorem chunk15 :
    ([1192, 1276, 1296, 1300, 1360] : List ℕ).all (fun n ↦ decide (packet n)) = true :=
  by decide +kernel
private theorem chunk20 :
    ([1380, 1612, 1692, 1732, 1932] : List ℕ).all (fun n ↦ decide (packet n)) = true :=
  by decide +kernel
private theorem chunk25 :
    ([1948, 1992, 2028, 2088, 2236] : List ℕ).all (fun n ↦ decide (packet n)) = true :=
  by decide +kernel
private theorem chunk30 :
    ([2356, 2392, 2440, 2520, 2548] : List ℕ).all (fun n ↦ decide (packet n)) = true :=
  by decide +kernel
private theorem chunk35 :
    ([2556, 2608, 2728, 2832, 2908] : List ℕ).all (fun n ↦ decide (packet n)) = true :=
  by decide +kernel
private theorem chunk40 :
    ([3040, 3168, 3180, 3220, 3252] : List ℕ).all (fun n ↦ decide (packet n)) = true :=
  by decide +kernel
private theorem chunk45 :
    ([3388, 3456, 3460, 3532, 3612] : List ℕ).all (fun n ↦ decide (packet n)) = true :=
  by decide +kernel
private theorem chunk50 :
    ([3700, 3708, 3768, 3796, 3820] : List ℕ).all (fun n ↦ decide (packet n)) = true :=
  by decide +kernel
private theorem chunk55 :
    ([3876, 3916, 3928] : List ℕ).all (fun n ↦ decide (packet n)) = true :=
  by decide +kernel

private theorem allC : cases.all (fun n ↦ decide (packet n)) = true := by
  change (([112, 256, 268, 568, 600]: List ℕ) ++
    ([756, 796, 808, 828, 856]: List ℕ) ++
    ([880, 936, 1048, 1092, 1116]: List ℕ) ++
    ([1192, 1276, 1296, 1300, 1360]: List ℕ) ++
    ([1380, 1612, 1692, 1732, 1932]: List ℕ) ++
    ([1948, 1992, 2028, 2088, 2236]: List ℕ) ++
    ([2356, 2392, 2440, 2520, 2548]: List ℕ) ++
    ([2556, 2608, 2728, 2832, 2908]: List ℕ) ++
    ([3040, 3168, 3180, 3220, 3252]: List ℕ) ++
    ([3388, 3456, 3460, 3532, 3612]: List ℕ) ++
    ([3700, 3708, 3768, 3796, 3820]: List ℕ) ++
    ([3876, 3916, 3928]: List ℕ)).all _ = true
  simp only [List.all_append, chunk0, chunk5, chunk10, chunk15, chunk20,
    chunk25, chunk30, chunk35, chunk40, chunk45,
    chunk50, chunk55, Bool.and_self]

private theorem cert (n : ℕ) (hn : n ∈ candidates) :
    (rootOf n : Fp n) ^ 2 = 13 ∧ (rootsC n).card = if n ∈ splitAt then 4 else 0 := by
  have hp := (List.mem_filter.mp hn).2
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq] at hp
  let : Fact (n + 1).Prime := ⟨hp.1.1.1⟩
  apply packet_sound; rw [candEq] at hn
  exact of_decide_eq_true (List.all_eq_true.mp allC n hn)

private theorem byPrime (n : ℕ) (hn : n ∈ candidates) (h0 : (rootsC n).card ≠ 4) :
    (rootsC n).card = 0 ∧ ∃ a : Fp n, a ^ 2 = 13 ∧
      let g : (Fp n)[X] := X ^ 2 - C (23 + 6 * a)
      let k : (Fp n)[X] := X ^ 2 - C (23 - 6 * a)
      (X ^ 2 - 23) ^ 2 - 468 = g * k ∧ g.natDegree = 2 ∧ k.natDegree = 2 ∧
        Irreducible g ∧ Irreducible k := by
  have hp : (n + 1).Prime := by
    have h := (List.mem_filter.mp hn).2
    simp only [eligible, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  let : Fact (n + 1).Prime := ⟨hp⟩
  obtain ⟨hs, hc⟩ := cert n hn
  have hz : (rootsC n).card = 0 := by split_ifs at hc <;> simp_all
  refine ⟨hz, rootOf n, hs, factors _ hs ?_⟩
  intro x hx
  have he := Finset.card_eq_zero.mp hz
  have hm : x ∈ rootsC n := Finset.mem_filter.mpr ⟨mem_univ _, hx⟩
  simp [he] at hm

private theorem ncount (m : ℕ) :
    (candidates.filter fun n ↦ (rootsC n).card == m) =
      cases.filter fun n ↦ (if n ∈ splitAt then 4 else 0 : ℕ) == m := by
  rw [← candEq]; apply List.filter_congr; intro n hn; rw [(cert n hn).2]

/-- **Quartic splitting above a pair of mutually square primes**

Take primes $p\le4000$ congruent to $1$ modulo $4$, other than $13$ and $61$, for which
both $13$ and $61$ are squares modulo $p$. There are 58 such primes. The quartic
$F(X)=X^4-46X^2+61$ has four roots at 24 of them and no roots at the other 34.
In the latter case it factors into two irreducible quadratics.

Indeed, $23^2-13\cdot6^2=61$. For $a^2=13$ the factors are $X^2-(23+6a)$ and $X^2-(23-6a)$.
Their constant terms have product 61, a nonzero square, so their square classes agree. At 937
the two values $465$ and $518$ are nonsquares.

Source: Barry Mazur, [*Primes, Knots and Po*](https://bpb-us-e1.wpmucdn.com/sites.harvard.edu/dist/a/189/files/2023/01/Primes-Knots-and-Po.pdf#page=12)
§3.1, p. 12. Mazur explains Rédei’s construction and credits D. Vogan with the linked example
$(13,61,937)$. The explicit norm solution, quartic and census are derived here. -/
public theorem quartic_splitting_above_thirteen_and_sixty_one :
    let eligible (p : ℕ) : Bool :=
      decide (p.Prime ∧ p % 4 = 1 ∧ p ≠ 13 ∧ p ≠ 61) &&
        (List.range p).any (fun x ↦ x * x % p == 13 % p) &&
        (List.range p).any (fun x ↦ x * x % p == 61 % p)
    let ps := (List.range 4000).filter fun n ↦ eligible (n + 1)
    let roots (n : ℕ) := Finset.univ.filter fun x : ZMod (n + 1) ↦ (x ^ 2 - 23) ^ 2 - 468 = 0
    ps.length = 58 ∧ (ps.filter fun n ↦ (roots n).card == 4).length = 24 ∧
      (ps.filter fun n ↦ (roots n).card == 0).length = 34 ∧
      (∀ n ∈ ps, (roots n).card ≠ 4 → (roots n).card = 0 ∧ ∃ a : ZMod (n + 1), a ^ 2 = 13 ∧
        let g : (ZMod (n + 1))[X] := X ^ 2 - C (23 + 6 * a)
        let k : (ZMod (n + 1))[X] := X ^ 2 - C (23 - 6 * a)
        (X ^ 2 - 23) ^ 2 - 468 = g * k ∧ g.natDegree = 2 ∧ k.natDegree = 2 ∧
          Irreducible g ∧ Irreducible k) ∧
      (386 ^ 2 = (13 : ZMod 937) ∧ 23 + 6 * (386 : ZMod 937) = 465 ∧
        23 - 6 * (386 : ZMod 937) = 518 ∧ ∀ y : ZMod 937, y ^ 2 ≠ 465 ∧ y ^ 2 ≠ 518) := by
  intro eligible ps roots
  refine ⟨?_, ?_, ?_, byPrime, by decide +kernel⟩
  · change candidates.length = 58; rw [candEq]; decide +kernel
  · change (candidates.filter fun n ↦ (rootsC n).card == 4).length = 24
    rw [ncount]; decide +kernel
  · change (candidates.filter fun n ↦ (rootsC n).card == 0).length = 34
    rw [ncount]; decide +kernel

end MetaMathlibExt
