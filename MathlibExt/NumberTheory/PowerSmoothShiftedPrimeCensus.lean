/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Primality
import Mathlib.Tactic

namespace MetaMathlibExt
open Finset

/-- All prime powers dividing the positive integer are at most the given bound. -/
public def boundedPrimePowers (B n : ℕ) : Prop :=
  0 < n ∧ ∀ p k : ℕ, p.Prime → p^k ∣ n → p^k ≤ B

private lemma small {B n : ℕ} (hn : 0 < n) (hb : n ≤ B) : boundedPrimePowers B n :=
  ⟨hn,fun _ _ _ d ↦ (Nat.le_of_dvd hn d).trans hb⟩
private lemma join {B a b : ℕ} (ha : boundedPrimePowers B a) (hb : boundedPrimePowers B b)
    (ab : a.Coprime b) : boundedPrimePowers B (a*b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1,fun p k pp d ↦ ?_⟩
  by_cases h : p ∣ a
  · have h' : ¬ p ∣ b := fun t ↦ pp.not_dvd_one (ab ▸ Nat.dvd_gcd h t)
    exact ha.2 _ _ pp (((pp.coprime_iff_not_dvd.mpr h').pow_left k).dvd_of_dvd_mul_right d)
  · exact hb.2 _ _ pp (((pp.coprime_iff_not_dvd.mpr h).pow_left k).dvd_of_dvd_mul_left d)
private lemma reject {B n p k : ℕ} (pp : p.Prime) (dv : p ^ k ∣ n) (big : B < p ^ k) :
    ¬boundedPrimePowers B n := fun h ↦ big.not_ge (h.2 _ _ pp dv)

private def primes : Finset ℕ := {39, 61, 63, 91, 121, 163, 169, 177, 189, 193, 211, 271,
    303, 331, 333, 339, 459, 471, 537, 543, 547, 561, 609, 661,
    669, 721, 751, 787, 789, 799, 841, 903, 921, 931, 933, 949,
    997}
private def accepted : Finset ℕ := {91, 333, 339, 561, 669, 921, 931}
private def firstWindow : Finset ℕ := {45, 48, 51, 52, 55, 56, 57, 60, 63, 65, 66, 68, 70, 72}
private def divisors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
    47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 101, 103, 107, 109,
    113, 139, 149, 151, 167, 173, 179, 193, 233, 239, 257, 353, 373, 409,
    431, 479, 541, 599, 743, 787, 811, 823, 1151, 1181, 1277, 1279, 1327, 1579,
    1597, 1601, 1699, 1723, 1951, 2111, 2281, 2341, 2633, 2657, 2767, 3929, 5689, 6337,
    10007, 12923, 14327, 14851, 17093, 25667, 30853,
    34519, 37579, 40111, 41413, 41813, 42979, 50273,
    50311, 57059, 59393, 88867, 141359, 166063, 167317,
    179903, 189997, 199039, 265841, 275489, 385223, 869179]
private lemma sieve : ∀ i : Fin 1001, i.val ∉ primes →
    divisors.any (fun d ↦ decide (1 < d ∧ d < 10^12 + i.val ∧ (10^12+i.val)%d=0)) := by
  decide +kernel
private lemma prime39 : Nat.Prime 1000000000039 := by
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 3, 13, 17, 29, 26005097] },
      .lucas { root := 5, primeFactors := [2, 13, 250049] },
      .lucas { root := 3, primeFactors := [2, 3907] },
      .lucas { root := 2, primeFactors := [2, 3, 7, 31] }])
private lemma prime61 : Nat.Prime 1000000000061 := by
    primality (cert := .witnesses [
      .lucas { root := 7, primeFactors := [2, 5, 3947, 12667849] },
      .lucas { root := 2, primeFactors := [2, 1973] },
      .lucas { root := 2, primeFactors := [2, 17, 29] },
      .lucas { root := 14, primeFactors := [2, 3, 23, 53, 433] }])
private lemma prime63 : Nat.Prime 1000000000063 := by
    primality (cert := .witnesses [
      .lucas { root := 5, primeFactors := [2, 3, 7, 47, 168861871] },
      .lucas { root := 6, primeFactors := [2, 3, 5, 479, 3917] },
      .lucas { root := 2, primeFactors := [2, 11, 89] }])
private lemma prime91 : Nat.Prime 1000000000091 := by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 5, 7, 13, 53, 1979, 10477] },
      .lucas { root := 2, primeFactors := [2, 23, 43] },
      .lucas { root := 2, primeFactors := [2, 3, 97] }])
private lemma prime121 : Nat.Prime 1000000000121 := by
    primality (cert := .witnesses [
      .lucas { root := 6, primeFactors := [2, 5, 11, 31, 73313783] },
      .lucas { root := 5, primeFactors := [2, 421, 87071] },
      .lucas { root := 17, primeFactors := [2, 5, 8707] },
      .lucas { root := 5, primeFactors := [2, 3, 1451] },
      .lucas { root := 2, primeFactors := [2, 5, 29] }])
private lemma prime163 : Nat.Prime 1000000000163 := by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 89, 5617977529] },
      .lucas { root := 7, primeFactors := [2, 3, 53, 167, 499] }])
private lemma prime169 : Nat.Prime 1000000000169 := by
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 13, 9615384617] },
      .lucas { root := 3, primeFactors := [2, 41, 61, 157, 3061] },
      .lucas { root := 6, primeFactors := [2, 3, 5, 17] }])
private lemma prime177 : Nat.Prime 1000000000177 := by
    primality (cert := .witnesses [
      .lucas { root := 7, primeFactors := [2, 3, 20833333337] },
      .lucas { root := 3, primeFactors := [2, 8273, 314779] },
      .lucas { root := 3, primeFactors := [2, 11, 47] },
      .lucas { root := 3, primeFactors := [2, 3, 23, 2281] },
      .lucas { root := 7, primeFactors := [2, 3, 5, 19] }])
private lemma prime189 : Nat.Prime 1000000000189 := by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 3, 7, 1322751323] },
      .lucas { root := 2, primeFactors := [2, 661375661] },
      .lucas { root := 12, primeFactors := [2, 5, 11, 751, 4003] },
      .lucas { root := 2, primeFactors := [2, 3, 23, 29] }])
private lemma prime193 : Nat.Prime 1000000000193 := by
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 2203, 7092601] },
      .lucas { root := 5, primeFactors := [2, 3, 367] },
      .lucas { root := 11, primeFactors := [2, 3, 5, 11821] },
      .lucas { root := 2, primeFactors := [2, 3, 5, 197] }])
private lemma prime211 : Nat.Prime 1000000000211 := by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 5, 33533, 2982137] },
      .lucas { root := 2, primeFactors := [2, 83, 101] },
      .lucas { root := 3, primeFactors := [2, 43, 8669] },
      .lucas { root := 2, primeFactors := [2, 11, 197] }])
private lemma prime271 : Nat.Prime 1000000000271 := by
    primality (cert := .witnesses [
      .lucas { root := 34, primeFactors := [2, 5, 29, 3448275863] },
      .lucas { root := 5, primeFactors := [2, 1724137931] },
      .lucas { root := 2, primeFactors := [2, 5, 139, 1240387] },
      .lucas { root := 2, primeFactors := [2, 3, 7, 4219] },
      .lucas { root := 2, primeFactors := [2, 3, 19, 37] }])
private lemma prime303 : Nat.Prime 1000000000303 := by
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 3, 53, 101, 149, 208961] },
      .lucas { root := 3, primeFactors := [2, 5, 653] }])
private lemma prime331 : Nat.Prime 1000000000331 := by
    primality (cert := .witnesses [
      .lucas { root := 6, primeFactors := [2, 5, 3779, 26462027] },
      .lucas { root := 2, primeFactors := [2, 1889] },
      .lucas { root := 3, primeFactors := [2, 59] },
      .lucas { root := 2, primeFactors := [2, 1069, 12377] },
      .lucas { root := 6, primeFactors := [2, 3, 89] },
      .lucas { root := 6, primeFactors := [2, 7, 13, 17] }])
private lemma prime333 : Nat.Prime 1000000000333 := by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 3, 23, 37, 59, 9377] },
      .lucas { root := 3, primeFactors := [2, 293] }])
private lemma prime339 : Nat.Prime 1000000000339 := by
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 3, 97, 18539, 92681] },
      .lucas { root := 6, primeFactors := [2, 13, 23, 31] },
      .lucas { root := 3, primeFactors := [2, 5, 7, 331] }])
private lemma prime459 : Nat.Prime 1000000000459 := by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 3, 6172839509] },
      .lucas { root := 2, primeFactors := [2, 11, 140291807] },
      .lucas { root := 5, primeFactors := [2, 70145903] },
      .lucas { root := 5, primeFactors := [2, 47, 746233] },
      .lucas { root := 5, primeFactors := [2, 3, 17, 31, 59] }])
private lemma prime471 : Nat.Prime 1000000000471 := by
    primality (cert := .witnesses [
      .lucas { root := 6, primeFactors := [2, 3, 5, 23, 523, 2771081] },
      .lucas { root := 3, primeFactors := [2, 5, 13, 73] }])
private lemma prime537 : Nat.Prime 1000000000537 := by
    primality (cert := .witnesses [
      .lucas { root := 10, primeFactors := [2, 3, 10589, 3934901] },
      .lucas { root := 2, primeFactors := [2, 2647] },
      .lucas { root := 3, primeFactors := [2, 3, 7] },
      .lucas { root := 2, primeFactors := [2, 5, 19, 109] }])
private lemma prime543 : Nat.Prime 1000000000543 := by
    primality (cert := .witnesses [
      .lucas { root := 5, primeFactors := [2, 3, 227, 734214391] },
      .lucas { root := 3, primeFactors := [2, 3, 5, 7, 13, 131, 2053] },
      .lucas { root := 2, primeFactors := [2, 3, 19] }])
private lemma prime547 : Nat.Prime 1000000000547 := by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 500000000273] },
      .lucas { root := 3, primeFactors := [2, 19, 307, 281971] },
      .lucas { root := 2, primeFactors := [2, 3, 5, 13, 241] }])
private lemma prime561 : Nat.Prime 1000000000561 := by
    primality (cert := .witnesses [
      .lucas { root := 59, primeFactors := [2, 3, 5, 11, 29, 151, 86501] },
      .lucas { root := 2, primeFactors := [2, 5, 173] }])
private lemma prime609 : Nat.Prime 1000000000609 := by
    primality (cert := .witnesses [
      .lucas { root := 19, primeFactors := [2, 3, 7, 23, 64699793] },
      .lucas { root := 3, primeFactors := [2, 101, 40037] },
      .lucas { root := 2, primeFactors := [2, 10009] },
      .lucas { root := 11, primeFactors := [2, 3, 139] }])
private lemma prime661 : Nat.Prime 1000000000661 := by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 5, 21943, 2278631] },
      .lucas { root := 5, primeFactors := [2, 3, 23, 53] },
      .lucas { root := 11, primeFactors := [2, 5, 191, 1193] },
      .lucas { root := 3, primeFactors := [2, 149] }])
private lemma prime669 : Nat.Prime 1000000000669 := by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 3, 2243, 4861, 7643] },
      .lucas { root := 2, primeFactors := [2, 19, 59] },
      .lucas { root := 11, primeFactors := [2, 3, 5] },
      .lucas { root := 2, primeFactors := [2, 3821] },
      .lucas { root := 3, primeFactors := [2, 5, 191] }])
private lemma prime721 : Nat.Prime 1000000000721 := by
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 5, 7, 41, 47, 132383] },
      .lucas { root := 5, primeFactors := [2, 66191] },
      .lucas { root := 11, primeFactors := [2, 5, 6619] },
      .lucas { root := 2, primeFactors := [2, 3, 1103] },
      .lucas { root := 5, primeFactors := [2, 19, 29] }])
private lemma prime751 : Nat.Prime 1000000000751 := by
    primality (cert := .witnesses [
      .lucas { root := 11, primeFactors := [2, 5, 23687, 168869] },
      .lucas { root := 5, primeFactors := [2, 13, 911] },
      .lucas { root := 2, primeFactors := [2, 7, 37, 163] }])
private lemma prime787 : Nat.Prime 1000000000787 := by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 17, 739, 39799411] },
      .lucas { root := 7, primeFactors := [2, 3, 5, 7, 79, 2399] },
      .lucas { root := 11, primeFactors := [2, 11, 109] }])
private lemma prime789 : Nat.Prime 1000000000789 := by
    primality (cert := .witnesses [
      .lucas { root := 6, primeFactors := [2, 3, 401, 1447, 143617] },
      .lucas { root := 3, primeFactors := [2, 3, 241] },
      .lucas { root := 5, primeFactors := [2, 3, 11, 17] }])
private lemma prime799 : Nat.Prime 1000000000799 := by
    primality (cert := .witnesses [
      .lucas { root := 7, primeFactors := [2, 293, 1706484643] },
      .lucas { root := 2, primeFactors := [2, 3, 29, 113, 229, 379] }])
private lemma prime841 : Nat.Prime 1000000000841 := by
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 5, 25000000021] },
      .lucas { root := 6, primeFactors := [2, 3, 5, 107, 1298027] },
      .lucas { root := 2, primeFactors := [2, 241, 2693] },
      .lucas { root := 2, primeFactors := [2, 673] }])
private lemma prime903 : Nat.Prime 1000000000903 := by
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 3, 7, 23809523831] },
      .lucas { root := 7, primeFactors := [2, 5, 4603, 517261] },
      .lucas { root := 2, primeFactors := [2, 3, 13, 59] },
      .lucas { root := 2, primeFactors := [2, 3, 5, 37, 233] }])
private lemma prime921 : Nat.Prime 1000000000921 := by
    primality (cert := .witnesses [
      .lucas { root := 7, primeFactors := [2, 3, 5, 97, 4493, 19121] },
      .lucas { root := 2, primeFactors := [2, 1123] },
      .lucas { root := 2, primeFactors := [2, 3, 11, 17] },
      .lucas { root := 6, primeFactors := [2, 5, 239] }])
private lemma prime931 : Nat.Prime 1000000000931 := by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 5, 7, 23, 397, 68023] },
      .lucas { root := 3, primeFactors := [2, 3, 3779] },
      .lucas { root := 2, primeFactors := [2, 1889] },
      .lucas { root := 3, primeFactors := [2, 59] }])
private lemma prime933 : Nat.Prime 1000000000933 := by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 3, 10723, 7771457] },
      .lucas { root := 2, primeFactors := [2, 3, 1787] },
      .lucas { root := 2, primeFactors := [2, 19, 47] },
      .lucas { root := 3, primeFactors := [2, 7, 11, 19, 83] }])
private lemma prime949 : Nat.Prime 1000000000949 := by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 13, 19230769249] },
      .lucas { root := 7, primeFactors := [2, 3, 509, 393557] },
      .lucas { root := 2, primeFactors := [2, 98389] },
      .lucas { root := 2, primeFactors := [2, 3, 911] }])
private lemma prime997 : Nat.Prime 1000000000997 := by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 227, 1033, 1066139] },
      .lucas { root := 5, primeFactors := [2, 3, 43] },
      .lucas { root := 2, primeFactors := [2, 17, 31357] },
      .lucas { root := 2, primeFactors := [2, 3, 13, 67] }])
private lemma primes_ok (i : ℕ) (hi : i ≤ 1000) : (10^12+i).Prime ↔ i∈primes := by
  constructor
  · intro h; by_contra hn
    obtain ⟨d,_,hd⟩ := List.any_eq_true.mp (sieve ⟨i,by omega⟩ hn)
    obtain ⟨lo,lt,dv⟩ := of_decide_eq_true hd
    change d < 10^12+i at lt
    exact ((Nat.dvd_prime h).mp (Nat.dvd_iff_mod_eq_zero.mpr dv)).elim lo.ne' lt.ne
  · intro h; simp only [primes,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl
    · exact prime39
    · exact prime61
    · exact prime63
    · exact prime91
    · exact prime121
    · exact prime163
    · exact prime169
    · exact prime177
    · exact prime189
    · exact prime193
    · exact prime211
    · exact prime271
    · exact prime303
    · exact prime331
    · exact prime333
    · exact prime339
    · exact prime459
    · exact prime471
    · exact prime537
    · exact prime543
    · exact prime547
    · exact prime561
    · exact prime609
    · exact prime661
    · exact prime669
    · exact prime721
    · exact prime751
    · exact prime787
    · exact prime789
    · exact prime799
    · exact prime841
    · exact prime903
    · exact prime921
    · exact prime931
    · exact prime933
    · exact prime949
    · exact prime997
private lemma small45 : boundedPrimePowers 20 45 := by
  apply join (a := 9) (b := 5) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma small46 : ¬boundedPrimePowers 20 46 :=
  reject (p := 23) (k := 1) (by norm_num) (by decide) (by decide)
private lemma small47 : ¬boundedPrimePowers 20 47 :=
  reject (p := 47) (k := 1) (by norm_num) (by decide) (by decide)
private lemma small48 : boundedPrimePowers 20 48 := by
  apply join (a := 16) (b := 3) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma small49 : ¬boundedPrimePowers 20 49 :=
  reject (p := 7) (k := 2) (by norm_num) (by decide) (by decide)
private lemma small50 : ¬boundedPrimePowers 20 50 :=
  reject (p := 5) (k := 2) (by norm_num) (by decide) (by decide)
private lemma small51 : boundedPrimePowers 20 51 := by
  apply join (a := 3) (b := 17) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma small52 : boundedPrimePowers 20 52 := by
  apply join (a := 4) (b := 13) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma small53 : ¬boundedPrimePowers 20 53 :=
  reject (p := 53) (k := 1) (by norm_num) (by decide) (by decide)
private lemma small54 : ¬boundedPrimePowers 20 54 :=
  reject (p := 3) (k := 3) (by norm_num) (by decide) (by decide)
private lemma small55 : boundedPrimePowers 20 55 := by
  apply join (a := 5) (b := 11) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma small56 : boundedPrimePowers 20 56 := by
  apply join (a := 8) (b := 7) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma small57 : boundedPrimePowers 20 57 := by
  apply join (a := 3) (b := 19) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma small58 : ¬boundedPrimePowers 20 58 :=
  reject (p := 29) (k := 1) (by norm_num) (by decide) (by decide)
private lemma small59 : ¬boundedPrimePowers 20 59 :=
  reject (p := 59) (k := 1) (by norm_num) (by decide) (by decide)
private lemma small60 : boundedPrimePowers 20 60 := by
  apply join (a := 4) (b := 15) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 3) (b := 5) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma small61 : ¬boundedPrimePowers 20 61 :=
  reject (p := 61) (k := 1) (by norm_num) (by decide) (by decide)
private lemma small62 : ¬boundedPrimePowers 20 62 :=
  reject (p := 31) (k := 1) (by norm_num) (by decide) (by decide)
private lemma small63 : boundedPrimePowers 20 63 := by
  apply join (a := 9) (b := 7) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma small64 : ¬boundedPrimePowers 20 64 :=
  reject (p := 2) (k := 6) (by norm_num) (by decide) (by decide)
private lemma small65 : boundedPrimePowers 20 65 := by
  apply join (a := 5) (b := 13) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma small66 : boundedPrimePowers 20 66 := by
  apply join (a := 2) (b := 33) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 3) (b := 11) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma small67 : ¬boundedPrimePowers 20 67 :=
  reject (p := 67) (k := 1) (by norm_num) (by decide) (by decide)
private lemma small68 : boundedPrimePowers 20 68 := by
  apply join (a := 4) (b := 17) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma small69 : ¬boundedPrimePowers 20 69 :=
  reject (p := 23) (k := 1) (by norm_num) (by decide) (by decide)
private lemma small70 : boundedPrimePowers 20 70 := by
  apply join (a := 2) (b := 35) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 5) (b := 7) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma small71 : ¬boundedPrimePowers 20 71 :=
  reject (p := 71) (k := 1) (by norm_num) (by decide) (by decide)
private lemma small72 : boundedPrimePowers 20 72 := by
  apply join (a := 8) (b := 9) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma small73 : ¬boundedPrimePowers 20 73 :=
  reject (p := 73) (k := 1) (by norm_num) (by decide) (by decide)
private lemma small74 : ¬boundedPrimePowers 20 74 :=
  reject (p := 37) (k := 1) (by norm_num) (by decide) (by decide)
private lemma small75 : ¬boundedPrimePowers 20 75 :=
  reject (p := 5) (k := 2) (by norm_num) (by decide) (by decide)
private lemma offset39 : ¬boundedPrimePowers 100000 1000000000038 :=
  reject (p := 26005097) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 5, primeFactors := [2, 13, 250049] },
      .lucas { root := 3, primeFactors := [2, 3907] },
      .lucas { root := 2, primeFactors := [2, 3, 7, 31] }])) (by decide) (by decide)
private lemma offset61 : ¬boundedPrimePowers 100000 1000000000060 :=
  reject (p := 12667849) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 14, primeFactors := [2, 3, 23, 53, 433] }])) (by decide) (by decide)
private lemma offset63 : ¬boundedPrimePowers 100000 1000000000062 :=
  reject (p := 168861871) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 6, primeFactors := [2, 3, 5, 479, 3917] },
      .lucas { root := 2, primeFactors := [2, 11, 89] }])) (by decide) (by decide)
private lemma offset91 : boundedPrimePowers 100000 1000000000090 := by
  apply join (a := 2) (b := 500000000045) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 5) (b := 100000000009) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 7) (b := 14285714287) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 13) (b := 1098901099) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 53) (b := 20733983) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 1979) (b := 10477) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma offset121 : ¬boundedPrimePowers 100000 1000000000120 :=
  reject (p := 73313783) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 5, primeFactors := [2, 421, 87071] },
      .lucas { root := 17, primeFactors := [2, 5, 8707] },
      .lucas { root := 5, primeFactors := [2, 3, 1451] },
      .lucas { root := 2, primeFactors := [2, 5, 29] }])) (by decide) (by decide)
private lemma offset163 : ¬boundedPrimePowers 100000 1000000000162 :=
  reject (p := 5617977529) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 7, primeFactors := [2, 3, 53, 167, 499] }])) (by decide) (by decide)
private lemma offset169 : ¬boundedPrimePowers 100000 1000000000168 :=
  reject (p := 9615384617) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 41, 61, 157, 3061] },
      .lucas { root := 6, primeFactors := [2, 3, 5, 17] }])) (by decide) (by decide)
private lemma offset177 : ¬boundedPrimePowers 100000 1000000000176 :=
  reject (p := 20833333337) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 8273, 314779] },
      .lucas { root := 3, primeFactors := [2, 11, 47] },
      .lucas { root := 3, primeFactors := [2, 3, 23, 2281] },
      .lucas { root := 7, primeFactors := [2, 3, 5, 19] }])) (by decide) (by decide)
private lemma offset189 : ¬boundedPrimePowers 100000 1000000000188 :=
  reject (p := 1322751323) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 661375661] },
      .lucas { root := 12, primeFactors := [2, 5, 11, 751, 4003] },
      .lucas { root := 2, primeFactors := [2, 3, 23, 29] }])) (by decide) (by decide)
private lemma offset193 : ¬boundedPrimePowers 100000 1000000000192 :=
  reject (p := 7092601) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 11, primeFactors := [2, 3, 5, 11821] },
      .lucas { root := 2, primeFactors := [2, 3, 5, 197] }])) (by decide) (by decide)
private lemma offset211 : ¬boundedPrimePowers 100000 1000000000210 :=
  reject (p := 2982137) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 43, 8669] },
      .lucas { root := 2, primeFactors := [2, 11, 197] }])) (by decide) (by decide)
private lemma offset271 : ¬boundedPrimePowers 100000 1000000000270 :=
  reject (p := 3448275863) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 5, primeFactors := [2, 1724137931] },
      .lucas { root := 2, primeFactors := [2, 5, 139, 1240387] },
      .lucas { root := 2, primeFactors := [2, 3, 7, 4219] },
      .lucas { root := 2, primeFactors := [2, 3, 19, 37] }])) (by decide) (by decide)
private lemma offset303 : ¬boundedPrimePowers 100000 1000000000302 :=
  reject (p := 208961) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 5, 653] }])) (by decide) (by decide)
private lemma offset331 : ¬boundedPrimePowers 100000 1000000000330 :=
  reject (p := 26462027) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 1069, 12377] },
      .lucas { root := 6, primeFactors := [2, 3, 89] },
      .lucas { root := 6, primeFactors := [2, 7, 13, 17] }])) (by decide) (by decide)
private lemma offset333 : boundedPrimePowers 100000 1000000000332 := by
  apply join (a := 4) (b := 250000000083) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 9) (b := 27777777787) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 23) (b := 1207729469) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 37) (b := 32641337) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 3481) (b := 9377) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma offset339 : boundedPrimePowers 100000 1000000000338 := by
  apply join (a := 2) (b := 500000000169) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 3) (b := 166666666723) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 97) (b := 1718213059) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 18539) (b := 92681) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma offset459 : ¬boundedPrimePowers 100000 1000000000458 :=
  reject (p := 6172839509) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 11, 140291807] },
      .lucas { root := 5, primeFactors := [2, 70145903] },
      .lucas { root := 5, primeFactors := [2, 47, 746233] },
      .lucas { root := 5, primeFactors := [2, 3, 17, 31, 59] }])) (by decide) (by decide)
private lemma offset471 : ¬boundedPrimePowers 100000 1000000000470 :=
  reject (p := 2771081) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 5, 13, 73] }])) (by decide) (by decide)
private lemma offset537 : ¬boundedPrimePowers 100000 1000000000536 :=
  reject (p := 3934901) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 5, 19, 109] }])) (by decide) (by decide)
private lemma offset543 : ¬boundedPrimePowers 100000 1000000000542 :=
  reject (p := 734214391) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 3, 5, 7, 13, 131, 2053] },
      .lucas { root := 2, primeFactors := [2, 3, 19] }])) (by decide) (by decide)
private lemma offset547 : ¬boundedPrimePowers 100000 1000000000546 :=
  reject (p := 500000000273) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 19, 307, 281971] },
      .lucas { root := 2, primeFactors := [2, 3, 5, 13, 241] }])) (by decide) (by decide)
private lemma offset561 : boundedPrimePowers 100000 1000000000560 := by
  apply join (a := 16) (b := 62500000035) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 3) (b := 20833333345) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 5) (b := 4166666669) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 11) (b := 378787879) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 29) (b := 13061651) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 151) (b := 86501) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma offset609 : ¬boundedPrimePowers 100000 1000000000608 :=
  reject (p := 64699793) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 101, 40037] },
      .lucas { root := 2, primeFactors := [2, 10009] },
      .lucas { root := 11, primeFactors := [2, 3, 139] }])) (by decide) (by decide)
private lemma offset661 : ¬boundedPrimePowers 100000 1000000000660 :=
  reject (p := 2278631) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 11, primeFactors := [2, 5, 191, 1193] },
      .lucas { root := 3, primeFactors := [2, 149] }])) (by decide) (by decide)
private lemma offset669 : boundedPrimePowers 100000 1000000000668 := by
  apply join (a := 4) (b := 250000000167) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 3) (b := 83333333389) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 2243) (b := 37152623) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 4861) (b := 7643) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma offset721 : ¬boundedPrimePowers 100000 1000000000720 :=
  reject (p := 132383) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 5, primeFactors := [2, 66191] },
      .lucas { root := 11, primeFactors := [2, 5, 6619] },
      .lucas { root := 2, primeFactors := [2, 3, 1103] },
      .lucas { root := 5, primeFactors := [2, 19, 29] }])) (by decide) (by decide)
private lemma offset751 : ¬boundedPrimePowers 100000 1000000000750 :=
  reject (p := 168869) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 7, 37, 163] }])) (by decide) (by decide)
private lemma offset787 : ¬boundedPrimePowers 100000 1000000000786 :=
  reject (p := 39799411) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 7, primeFactors := [2, 3, 5, 7, 79, 2399] },
      .lucas { root := 11, primeFactors := [2, 11, 109] }])) (by decide) (by decide)
private lemma offset789 : ¬boundedPrimePowers 100000 1000000000788 :=
  reject (p := 143617) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 5, primeFactors := [2, 3, 11, 17] }])) (by decide) (by decide)
private lemma offset799 : ¬boundedPrimePowers 100000 1000000000798 :=
  reject (p := 1706484643) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 3, 29, 113, 229, 379] }])) (by decide) (by decide)
private lemma offset841 : ¬boundedPrimePowers 100000 1000000000840 :=
  reject (p := 25000000021) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 6, primeFactors := [2, 3, 5, 107, 1298027] },
      .lucas { root := 2, primeFactors := [2, 241, 2693] },
      .lucas { root := 2, primeFactors := [2, 673] }])) (by decide) (by decide)
private lemma offset903 : ¬boundedPrimePowers 100000 1000000000902 :=
  reject (p := 23809523831) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 7, primeFactors := [2, 5, 4603, 517261] },
      .lucas { root := 2, primeFactors := [2, 3, 13, 59] },
      .lucas { root := 2, primeFactors := [2, 3, 5, 37, 233] }])) (by decide) (by decide)
private lemma offset921 : boundedPrimePowers 100000 1000000000920 := by
  apply join (a := 8) (b := 125000000115) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 3) (b := 41666666705) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 5) (b := 8333333341) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 97) (b := 85910653) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 4493) (b := 19121) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma offset931 : boundedPrimePowers 100000 1000000000930 := by
  apply join (a := 2) (b := 500000000465) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 5) (b := 100000000093) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 7) (b := 14285714299) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 529) (b := 27005131) (small (by decide) (by decide)) _ (by decide)
  apply join (a := 397) (b := 68023) (small (by decide) (by decide)) _ (by decide)
  exact small (by decide) (by decide)
private lemma offset933 : ¬boundedPrimePowers 100000 1000000000932 :=
  reject (p := 7771457) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 7, 11, 19, 83] }])) (by decide) (by decide)
private lemma offset949 : ¬boundedPrimePowers 100000 1000000000948 :=
  reject (p := 19230769249) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 7, primeFactors := [2, 3, 509, 393557] },
      .lucas { root := 2, primeFactors := [2, 98389] },
      .lucas { root := 2, primeFactors := [2, 3, 911] }])) (by decide) (by decide)
private lemma offset997 : ¬boundedPrimePowers 100000 1000000000996 :=
  reject (p := 1066139) (k := 1) (by
    primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 17, 31357] },
      .lucas { root := 2, primeFactors := [2, 3, 13, 67] }])) (by decide) (by decide)
private lemma small_ok (n : ℕ) (h : n ∈ Finset.Icc 45 75) :
    boundedPrimePowers 20 n ↔ n∈firstWindow := by
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp h; interval_cases n
  · exact iff_of_true small45 (by decide)
  · exact iff_of_false small46 (by decide)
  · exact iff_of_false small47 (by decide)
  · exact iff_of_true small48 (by decide)
  · exact iff_of_false small49 (by decide)
  · exact iff_of_false small50 (by decide)
  · exact iff_of_true small51 (by decide)
  · exact iff_of_true small52 (by decide)
  · exact iff_of_false small53 (by decide)
  · exact iff_of_false small54 (by decide)
  · exact iff_of_true small55 (by decide)
  · exact iff_of_true small56 (by decide)
  · exact iff_of_true small57 (by decide)
  · exact iff_of_false small58 (by decide)
  · exact iff_of_false small59 (by decide)
  · exact iff_of_true small60 (by decide)
  · exact iff_of_false small61 (by decide)
  · exact iff_of_false small62 (by decide)
  · exact iff_of_true small63 (by decide)
  · exact iff_of_false small64 (by decide)
  · exact iff_of_true small65 (by decide)
  · exact iff_of_true small66 (by decide)
  · exact iff_of_false small67 (by decide)
  · exact iff_of_true small68 (by decide)
  · exact iff_of_false small69 (by decide)
  · exact iff_of_true small70 (by decide)
  · exact iff_of_false small71 (by decide)
  · exact iff_of_true small72 (by decide)
  · exact iff_of_false small73 (by decide)
  · exact iff_of_false small74 (by decide)
  · exact iff_of_false small75 (by decide)
private lemma big_ok (i : ℕ) (h : i ∈ primes) :
    boundedPrimePowers 100000 (10^12+i-1) ↔ i∈accepted := by
  simp only [primes,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl
  · exact iff_of_false offset39 (by decide)
  · exact iff_of_false offset61 (by decide)
  · exact iff_of_false offset63 (by decide)
  · exact iff_of_true offset91 (by decide)
  · exact iff_of_false offset121 (by decide)
  · exact iff_of_false offset163 (by decide)
  · exact iff_of_false offset169 (by decide)
  · exact iff_of_false offset177 (by decide)
  · exact iff_of_false offset189 (by decide)
  · exact iff_of_false offset193 (by decide)
  · exact iff_of_false offset211 (by decide)
  · exact iff_of_false offset271 (by decide)
  · exact iff_of_false offset303 (by decide)
  · exact iff_of_false offset331 (by decide)
  · exact iff_of_true offset333 (by decide)
  · exact iff_of_true offset339 (by decide)
  · exact iff_of_false offset459 (by decide)
  · exact iff_of_false offset471 (by decide)
  · exact iff_of_false offset537 (by decide)
  · exact iff_of_false offset543 (by decide)
  · exact iff_of_false offset547 (by decide)
  · exact iff_of_true offset561 (by decide)
  · exact iff_of_false offset609 (by decide)
  · exact iff_of_false offset661 (by decide)
  · exact iff_of_true offset669 (by decide)
  · exact iff_of_false offset721 (by decide)
  · exact iff_of_false offset751 (by decide)
  · exact iff_of_false offset787 (by decide)
  · exact iff_of_false offset789 (by decide)
  · exact iff_of_false offset799 (by decide)
  · exact iff_of_false offset841 (by decide)
  · exact iff_of_false offset903 (by decide)
  · exact iff_of_true offset921 (by decide)
  · exact iff_of_true offset931 (by decide)
  · exact iff_of_false offset933 (by decide)
  · exact iff_of_false offset949 (by decide)
  · exact iff_of_false offset997 (by decide)

/-- **Two exact finite counts for power-smooth integers.**
Fourteen integers from forty-five through seventy-five have all their prime powers at most
twenty. In the interval from one trillion to one trillion plus one thousand there are
thirty-seven primes; precisely seven have all prime powers of their predecessor at most one
hundred thousand. The offsets identify those seven primes individually.

Source: posed as an exercise in William Stein, *Elementary Number Theory: Primes,
Congruences, and Secrets*, §6.6, Exercise 6.10, p. 147, with Definition 6.3.1, p. 129,
<https://wstein.org/ent/ent.pdf#page=154>. The first count is given in the exercise; the lists
and the second count are derived. -/
public theorem power_smooth_window_and_shifted_prime_census :
    let A := {n : ℕ | 45≤n ∧ n≤75 ∧ boundedPrimePowers 20 n}
    let P := {i : ℕ | i≤1000 ∧ (10^12+i).Prime}
    let S := {i : ℕ | i∈P ∧ boundedPrimePowers 100000 (10^12+i-1)}
    A={45, 48, 51, 52, 55, 56, 57, 60, 63, 65, 66, 68, 70, 72} ∧ A.ncard=14 ∧ P.ncard=37 ∧
    S={91, 333, 339, 561, 669, 921, 931} ∧ S.ncard=7 := by
  dsimp only
  have a : {n : ℕ | 45≤n ∧ n≤75 ∧ boundedPrimePowers 20 n}=firstWindow := by
    ext n; change _ ↔ n∈firstWindow; constructor
    · rintro ⟨lo,hi,ok⟩; exact (small_ok n (Finset.mem_Icc.mpr ⟨lo,hi⟩)).mp ok
    · intro h; have m := (by decide : firstWindow ⊆ Finset.Icc 45 75) h
      exact ⟨(Finset.mem_Icc.mp m).1,(Finset.mem_Icc.mp m).2,(small_ok n m).mpr h⟩
  have p : {i : ℕ | i≤1000 ∧ (10^12+i).Prime}=primes := by
    ext i; change _ ↔ i∈primes; constructor
    · rintro ⟨hi,hp⟩; exact (primes_ok i hi).mp hp
    · intro h; have hi : i≤1000 := by
        simp only [primes,Finset.mem_insert,Finset.mem_singleton] at h; omega
      exact ⟨hi,(primes_ok _ hi).mpr h⟩
  rw [a,p]
  have s : {i : ℕ | i∈(primes:Set ℕ) ∧ boundedPrimePowers 100000 (10^12+i-1)}=accepted := by
    ext i; change _ ↔ i∈accepted; constructor
    · rintro ⟨h,k⟩; exact (big_ok _ h).mp k
    · intro h; have hp := (by decide : accepted ⊆ primes) h; exact ⟨hp,(big_ok _ hp).mpr h⟩
  rw [s]; simp only [Set.ncard_coe_finset]; refine ⟨?_,by decide,by decide,?_,by decide⟩
  · ext i; simp [firstWindow]
  · ext i; simp [accepted]

end MetaMathlibExt
