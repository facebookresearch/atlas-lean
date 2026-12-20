/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ClarkWilson
open Finset
public def U (n : ℕ) := ∏ a ∈ (range n).filter (fun a => a.Coprime n), a
public abbrev I := Fin 192
public def primeAt (i : I) : ℕ := ((#[11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,
    83,89,97,101,103,107,109,113,
    127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,
    239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,
    367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,
    491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,
    631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,
    769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,
    919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,
    1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,
    1171,1181,1187,1193] : Array ℕ).getD i.val 0)
private def result (i : I) : ℕ := ((#[271195,226682,935222,1787920,2788038,6986449,1576506,
    1781144,4595445,5646460,1972685,
    41205487,34958386,44599297,75836363,41335491,15743400,4723174,130921960,97761784,
    196111497,278314793,92707623,171867039,58960063,313988242,86366351,558465839,
    671517694,167730606,1029484807,427592439,247100260,953939897,287354229,1393311207,
    61658878,687075096,843495920,1635134215,776564545,1649972283,2107814885,1465782123,
    1268554316,2901245656,1988503784,4200862849,1299261608,2855147842,4444373732,
    1749986484,5502623113,3670444597,4794008808,4221282318,6077149359,2147958975,
    7627129798,2335585743,9583729786,4973043062,4855245697,1430750014,5439745501,
    10639775588,6594916147,11967870993,16745469028,8227887641,8149803761,18143790827,
    5847781374,14042884486,20394685165,17069976148,3864388816,338121099,16391985520,
    25553127384,3592263249,19585531477,17793861919,7617170891,7069588975,30508874775,
    28250040932,8276917384,33479144700,17428123070,28140980750,5140892387,30281277846,
    22278363255,27176562183,35789906937,40002972073,50133439476,49192677304,40712063232,
    37477027134,61414933721,32376397075,17475834531,45985125775,21171205833,60965370082,
    39019753655,49273428114,65587719737,490772871,50956440508,16241817992,56373106119,
    12725417167,46549847583,43601919110,5378572256,102144950986,23890049814,76327323094,
    34774490878,62997448424,83976611601,26848892253,23631969845,62844464670,54085880332,
    73350326960,62900544834,71484792219,100605944545,69835810738,162980872776,
    103151659647,38617520348,18190850840,34585049458,3872256151,135494966300,193709240838,
    151899418826,77224053607,91843784152,190635304168,161875445495,11008252214,
    182051252244,19841121259,132895722317,239482718147,51569899844,185832238922,
    204858000229,107096007901,36411453926,276134534887,85928290442,138364695785,
    157758417580,134091459160,35176194957,193812378222,217466135510,281559502631,
    355960974272,227080367473,2341328613,58315445714,30961486102,221730954600,
    106817394720,180447368172,17017240010,125381236933,37333001287,247379113248,
    94160964276,333768792456,239514038016,191648299375,153285248061,183951834760,
    384064578283,384199144827,509582352007,67953671507,103446889183,192993848454,
    256196529023,252567310325,485887844744] : Array ℕ).getD i.val 0)
private def keep (q x : ℕ) := if x % q = 0 then 1 else x
private def block (q j : ℕ) :=
  let i := 7*j
  keep q (i+1) * keep q (i+2) * keep q (i+3) * keep q (i+4) * keep q (i+5) * keep q (i+6)
private def run (q m : ℕ) : ℕ → ℕ
  | 0 => 1%m
  | k+1 => (run q m k * block q k)%m
private def term (q k : ℕ) := if k % 7 = 0 then 1 else keep q k
private lemma chunks (q k : ℕ) : ∏ x ∈ range 7, term q (7*k+x) = block q k := by
  simp only [term, block, prod_range_succ, prod_range_zero, Nat.add_zero];
  have e (r : ℕ) : (7*k+r)%7 = r%7 := Nat.mul_add_mod ..
  simp only [e]; norm_num
private lemma loop (q m k : ℕ) : run q m k = (∏ a ∈ range (7*k), term q a)%m := by
  induction k with
  | zero => simp [run]
  | succ k ih => rw [run,ih, Nat.mul_succ, Finset.prod_range_add, chunks, Nat.mod_mul_mod]
private lemma eqRun (q : ℕ) (hp : q.Prime) : U (7*q) % (7*q)^3 = run q ((7*q)^3) q := by
  rw [loop,U,prod_filter]; congr 1; apply prod_congr rfl; intro a _
  have h : a.Coprime (7*q) ↔ ¬7 ∣ a ∧ ¬q ∣ a := by
    rw [Nat.coprime_mul_iff_right,(Nat.coprime_comm : a.Coprime 7 ↔ _),(Nat.coprime_comm :
      a.Coprime q ↔ _),
      (by decide : Nat.Prime 7).coprime_iff_not_dvd,hp.coprime_iff_not_dvd]
  simp only [term,keep,Nat.dvd_iff_mod_eq_zero] at h ⊢
  by_cases s : a%7=0 <;> by_cases t : a%q=0 <;> simp_all
private def evalAt (i : I) := run (primeAt i) ((7*primeAt i)^3) (primeAt i) = result i
private instance evalDec (i : I) : Decidable (evalAt i) := by unfold evalAt; infer_instance
private def fastPrime (n : ℕ) : Bool :=
  if n ≤ 35 then decide n.Prime else decide (n.Coprime 200560490130)
private lemma prime_iff (n : ℕ) (bd : n ≤ 1200) : fastPrime n = true ↔ n.Prime := by
  unfold fastPrime; split
  · simp
  · rename_i hn
    rw [decide_eq_true_eq, ← (show primorial 35 = 200560490130 by decide +kernel)]
    constructor
    · intro co; by_contra np
      have mp := Nat.minFac_prime (show n ≠ 1 by omega)
      have sq := Nat.minFac_sq_le_self (by omega : 0 < n) np
      have sm : n.minFac ≤ 35 := by nlinarith
      exact mp.ne_one (Nat.eq_one_of_dvd_coprimes co (Nat.minFac_dvd n)
        (mp.dvd_primorial_iff.mpr sm))
    · intro hp; exact hp.coprime_iff_not_dvd.mpr (fun dv => hn (hp.dvd_primorial_iff.mp dv))
private lemma primeAtPrime (i : I) : (primeAt i).Prime :=
  (prime_iff _ ((by decide +kernel : ∀ i : I, primeAt i ≤ 1200) i)).mp
    ((by decide +kernel : ∀ i : I, fastPrime (primeAt i) = true) i)
private def test (k : ℕ) := evalAt (Fin.ofNat 192 k)
private instance testDec (k : ℕ) : Decidable (test k) := evalDec _
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt0 : ∀ u : Fin 4, test (0 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt4 : ∀ u : Fin 4, test (4 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt8 : ∀ u : Fin 4, test (8 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt12 : ∀ u : Fin 4, test (12 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt16 : ∀ u : Fin 4, test (16 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt20 : ∀ u : Fin 4, test (20 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt24 : ∀ u : Fin 4, test (24 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt28 : ∀ u : Fin 4, test (28 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt32 : ∀ u : Fin 4, test (32 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt36 : ∀ u : Fin 4, test (36 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt40 : ∀ u : Fin 4, test (40 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt44 : ∀ u : Fin 4, test (44 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt48 : ∀ u : Fin 4, test (48 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt52 : ∀ u : Fin 4, test (52 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt56 : ∀ u : Fin 4, test (56 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt60 : ∀ u : Fin 4, test (60 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt64 : ∀ u : Fin 4, test (64 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt68 : ∀ u : Fin 4, test (68 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt72 : ∀ u : Fin 4, test (72 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt76 : ∀ u : Fin 4, test (76 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt80 : ∀ u : Fin 4, test (80 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt84 : ∀ u : Fin 4, test (84 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt88 : ∀ u : Fin 4, test (88 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt92 : ∀ u : Fin 4, test (92 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt96 : ∀ u : Fin 4, test (96 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt100 : ∀ u : Fin 4, test (100 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt104 : ∀ u : Fin 4, test (104 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt108 : ∀ u : Fin 4, test (108 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt112 : ∀ u : Fin 4, test (112 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt116 : ∀ u : Fin 4, test (116 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt120 : ∀ u : Fin 4, test (120 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt124 : ∀ u : Fin 4, test (124 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt128 : ∀ u : Fin 4, test (128 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt132 : ∀ u : Fin 4, test (132 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt136 : ∀ u : Fin 4, test (136 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt140 : ∀ u : Fin 4, test (140 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt144 : ∀ u : Fin 4, test (144 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt148 : ∀ u : Fin 4, test (148 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt152 : ∀ u : Fin 4, test (152 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt156 : ∀ u : Fin 4, test (156 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt160 : ∀ u : Fin 4, test (160 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt164 : ∀ u : Fin 4, test (164 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt168 : ∀ u : Fin 4, test (168 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt172 : ∀ u : Fin 4, test (172 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt176 : ∀ u : Fin 4, test (176 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt180 : ∀ u : Fin 4, test (180 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt184 : ∀ u : Fin 4, test (184 + u.val) := by decide +kernel
set_option maxRecDepth 16000 in
-- Reduce seven consecutive factors at a time up to the prescribed semiprime.
private lemma allValuesAt188 : ∀ u : Fin 4, test (188 + u.val) := by decide +kernel
private lemma allValuesFrom0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 48) : test n := by
  by_cases h0 : n < 4
  · exact (show 0 + (n-0) = n by omega) ▸ allValuesAt0 ⟨n - 0, by omega⟩
  by_cases h4 : n < 8
  · exact (show 4 + (n-4) = n by omega) ▸ allValuesAt4 ⟨n - 4, by omega⟩
  by_cases h8 : n < 12
  · exact (show 8 + (n-8) = n by omega) ▸ allValuesAt8 ⟨n - 8, by omega⟩
  by_cases h12 : n < 16
  · exact (show 12 + (n-12) = n by omega) ▸ allValuesAt12 ⟨n - 12, by omega⟩
  by_cases h16 : n < 20
  · exact (show 16 + (n-16) = n by omega) ▸ allValuesAt16 ⟨n - 16, by omega⟩
  by_cases h20 : n < 24
  · exact (show 20 + (n-20) = n by omega) ▸ allValuesAt20 ⟨n - 20, by omega⟩
  by_cases h24 : n < 28
  · exact (show 24 + (n-24) = n by omega) ▸ allValuesAt24 ⟨n - 24, by omega⟩
  by_cases h28 : n < 32
  · exact (show 28 + (n-28) = n by omega) ▸ allValuesAt28 ⟨n - 28, by omega⟩
  by_cases h32 : n < 36
  · exact (show 32 + (n-32) = n by omega) ▸ allValuesAt32 ⟨n - 32, by omega⟩
  by_cases h36 : n < 40
  · exact (show 36 + (n-36) = n by omega) ▸ allValuesAt36 ⟨n - 36, by omega⟩
  by_cases h40 : n < 44
  · exact (show 40 + (n-40) = n by omega) ▸ allValuesAt40 ⟨n - 40, by omega⟩
  exact (show 44 + (n-44) = n by omega) ▸ allValuesAt44 ⟨n - 44, by omega⟩
private lemma allValuesFrom48 (n : ℕ) (lo : 48 ≤ n) (hi : n < 96) : test n := by
  by_cases h48 : n < 52
  · exact (show 48 + (n-48) = n by omega) ▸ allValuesAt48 ⟨n - 48, by omega⟩
  by_cases h52 : n < 56
  · exact (show 52 + (n-52) = n by omega) ▸ allValuesAt52 ⟨n - 52, by omega⟩
  by_cases h56 : n < 60
  · exact (show 56 + (n-56) = n by omega) ▸ allValuesAt56 ⟨n - 56, by omega⟩
  by_cases h60 : n < 64
  · exact (show 60 + (n-60) = n by omega) ▸ allValuesAt60 ⟨n - 60, by omega⟩
  by_cases h64 : n < 68
  · exact (show 64 + (n-64) = n by omega) ▸ allValuesAt64 ⟨n - 64, by omega⟩
  by_cases h68 : n < 72
  · exact (show 68 + (n-68) = n by omega) ▸ allValuesAt68 ⟨n - 68, by omega⟩
  by_cases h72 : n < 76
  · exact (show 72 + (n-72) = n by omega) ▸ allValuesAt72 ⟨n - 72, by omega⟩
  by_cases h76 : n < 80
  · exact (show 76 + (n-76) = n by omega) ▸ allValuesAt76 ⟨n - 76, by omega⟩
  by_cases h80 : n < 84
  · exact (show 80 + (n-80) = n by omega) ▸ allValuesAt80 ⟨n - 80, by omega⟩
  by_cases h84 : n < 88
  · exact (show 84 + (n-84) = n by omega) ▸ allValuesAt84 ⟨n - 84, by omega⟩
  by_cases h88 : n < 92
  · exact (show 88 + (n-88) = n by omega) ▸ allValuesAt88 ⟨n - 88, by omega⟩
  exact (show 92 + (n-92) = n by omega) ▸ allValuesAt92 ⟨n - 92, by omega⟩
private lemma allValuesFrom96 (n : ℕ) (lo : 96 ≤ n) (hi : n < 144) : test n := by
  by_cases h96 : n < 100
  · exact (show 96 + (n-96) = n by omega) ▸ allValuesAt96 ⟨n - 96, by omega⟩
  by_cases h100 : n < 104
  · exact (show 100 + (n-100) = n by omega) ▸ allValuesAt100 ⟨n - 100, by omega⟩
  by_cases h104 : n < 108
  · exact (show 104 + (n-104) = n by omega) ▸ allValuesAt104 ⟨n - 104, by omega⟩
  by_cases h108 : n < 112
  · exact (show 108 + (n-108) = n by omega) ▸ allValuesAt108 ⟨n - 108, by omega⟩
  by_cases h112 : n < 116
  · exact (show 112 + (n-112) = n by omega) ▸ allValuesAt112 ⟨n - 112, by omega⟩
  by_cases h116 : n < 120
  · exact (show 116 + (n-116) = n by omega) ▸ allValuesAt116 ⟨n - 116, by omega⟩
  by_cases h120 : n < 124
  · exact (show 120 + (n-120) = n by omega) ▸ allValuesAt120 ⟨n - 120, by omega⟩
  by_cases h124 : n < 128
  · exact (show 124 + (n-124) = n by omega) ▸ allValuesAt124 ⟨n - 124, by omega⟩
  by_cases h128 : n < 132
  · exact (show 128 + (n-128) = n by omega) ▸ allValuesAt128 ⟨n - 128, by omega⟩
  by_cases h132 : n < 136
  · exact (show 132 + (n-132) = n by omega) ▸ allValuesAt132 ⟨n - 132, by omega⟩
  by_cases h136 : n < 140
  · exact (show 136 + (n-136) = n by omega) ▸ allValuesAt136 ⟨n - 136, by omega⟩
  exact (show 140 + (n-140) = n by omega) ▸ allValuesAt140 ⟨n - 140, by omega⟩
private lemma allValuesFrom144 (n : ℕ) (lo : 144 ≤ n) (hi : n < 192) : test n := by
  by_cases h144 : n < 148
  · exact (show 144 + (n-144) = n by omega) ▸ allValuesAt144 ⟨n - 144, by omega⟩
  by_cases h148 : n < 152
  · exact (show 148 + (n-148) = n by omega) ▸ allValuesAt148 ⟨n - 148, by omega⟩
  by_cases h152 : n < 156
  · exact (show 152 + (n-152) = n by omega) ▸ allValuesAt152 ⟨n - 152, by omega⟩
  by_cases h156 : n < 160
  · exact (show 156 + (n-156) = n by omega) ▸ allValuesAt156 ⟨n - 156, by omega⟩
  by_cases h160 : n < 164
  · exact (show 160 + (n-160) = n by omega) ▸ allValuesAt160 ⟨n - 160, by omega⟩
  by_cases h164 : n < 168
  · exact (show 164 + (n-164) = n by omega) ▸ allValuesAt164 ⟨n - 164, by omega⟩
  by_cases h168 : n < 172
  · exact (show 168 + (n-168) = n by omega) ▸ allValuesAt168 ⟨n - 168, by omega⟩
  by_cases h172 : n < 176
  · exact (show 172 + (n-172) = n by omega) ▸ allValuesAt172 ⟨n - 172, by omega⟩
  by_cases h176 : n < 180
  · exact (show 176 + (n-176) = n by omega) ▸ allValuesAt176 ⟨n - 176, by omega⟩
  by_cases h180 : n < 184
  · exact (show 180 + (n-180) = n by omega) ▸ allValuesAt180 ⟨n - 180, by omega⟩
  by_cases h184 : n < 188
  · exact (show 184 + (n-184) = n by omega) ▸ allValuesAt184 ⟨n - 184, by omega⟩
  exact (show 188 + (n-188) = n by omega) ▸ allValuesAt188 ⟨n - 188, by omega⟩
private lemma allValues (n : ℕ) (lo : 0 ≤ n) (hi : n < 192) : test n := by
  by_cases h0 : n < 48
  · exact allValuesFrom0 n (by omega) (by omega)
  by_cases h48 : n < 96
  · exact allValuesFrom48 n (by omega) (by omega)
  by_cases h96 : n < 144
  · exact allValuesFrom96 n (by omega) (by omega)
  exact allValuesFrom144 n (by omega) (by omega)
private lemma evalAll (i : I) : U (7*primeAt i) % (7*primeAt i)^3 = result i := by
  have h := allValues i.val (Nat.zero_le _) i.isLt
  change evalAt (Fin.ofNat 192 i.val) at h
  rw [show Fin.ofNat 192 i.val = i by apply Fin.ext; simp] at h
  exact (eqRun _ (primeAtPrime i)).trans h
public def squareResidues : Finset ℕ := {1,2,20,33,45,46}
public def first (q : ℕ) := U (7*q) ≡ 1 [MOD 7*(7*q)]
public def second (q : ℕ) := U (7*q) ≡ 1 [MOD q*(7*q)]
public def localBlock (l r : ℕ) := r^(l-1)*U (l*r) ≡ (l-1).factorial^(r-1) [MOD l^2]
private def facts (i : I) := let q := primeAt i; let n := 7*q; let v := result i
  v % n = 1 ∧ (v % (7*n) = 1 ↔ q%49 ∈ squareResidues) ∧
  (v % (q*n) = 1 ↔ q = 853) ∧ (v % n^2 = 1 ↔ q = 853) ∧
  q^6*v ≡ (6 : ℕ).factorial^(q-1) [MOD 49] ∧
  7^(q-1)*v ≡ (q-1).factorial^6 [MOD q^2]
private instance factsDec (i : I) : Decidable (facts i) := by
  unfold facts; dsimp only; infer_instance
private def arithmetic (k : ℕ) := facts (Fin.ofNat 192 k)
private instance arDec (k : ℕ) : Decidable (arithmetic k) := factsDec _
private lemma allFactsAt0 : ∀ u : Fin 12, arithmetic (0 + u.val) := by decide +kernel
private lemma allFactsAt12 : ∀ u : Fin 12, arithmetic (12 + u.val) := by decide +kernel
private lemma allFactsAt24 : ∀ u : Fin 12, arithmetic (24 + u.val) := by decide +kernel
private lemma allFactsAt36 : ∀ u : Fin 12, arithmetic (36 + u.val) := by decide +kernel
private lemma allFactsAt48 : ∀ u : Fin 12, arithmetic (48 + u.val) := by decide +kernel
private lemma allFactsAt60 : ∀ u : Fin 12, arithmetic (60 + u.val) := by decide +kernel
private lemma allFactsAt72 : ∀ u : Fin 12, arithmetic (72 + u.val) := by decide +kernel
private lemma allFactsAt84 : ∀ u : Fin 12, arithmetic (84 + u.val) := by decide +kernel
private lemma allFactsAt96 : ∀ u : Fin 12, arithmetic (96 + u.val) := by decide +kernel
private lemma allFactsAt108 : ∀ u : Fin 12, arithmetic (108 + u.val) := by decide +kernel
private lemma allFactsAt120 : ∀ u : Fin 12, arithmetic (120 + u.val) := by decide +kernel
private lemma allFactsAt132 : ∀ u : Fin 12, arithmetic (132 + u.val) := by decide +kernel
private lemma allFactsAt144 : ∀ u : Fin 12, arithmetic (144 + u.val) := by decide +kernel
private lemma allFactsAt156 : ∀ u : Fin 12, arithmetic (156 + u.val) := by decide +kernel
private lemma allFactsAt168 : ∀ u : Fin 12, arithmetic (168 + u.val) := by decide +kernel
private lemma allFactsAt180 : ∀ u : Fin 12, arithmetic (180 + u.val) := by decide +kernel
private lemma allFacts (n : ℕ) (lo : 0 ≤ n) (hi : n < 192) : arithmetic n := by
  by_cases h0 : n < 12
  · exact (show 0 + (n-0) = n by omega) ▸ allFactsAt0 ⟨n - 0, by omega⟩
  by_cases h12 : n < 24
  · exact (show 12 + (n-12) = n by omega) ▸ allFactsAt12 ⟨n - 12, by omega⟩
  by_cases h24 : n < 36
  · exact (show 24 + (n-24) = n by omega) ▸ allFactsAt24 ⟨n - 24, by omega⟩
  by_cases h36 : n < 48
  · exact (show 36 + (n-36) = n by omega) ▸ allFactsAt36 ⟨n - 36, by omega⟩
  by_cases h48 : n < 60
  · exact (show 48 + (n-48) = n by omega) ▸ allFactsAt48 ⟨n - 48, by omega⟩
  by_cases h60 : n < 72
  · exact (show 60 + (n-60) = n by omega) ▸ allFactsAt60 ⟨n - 60, by omega⟩
  by_cases h72 : n < 84
  · exact (show 72 + (n-72) = n by omega) ▸ allFactsAt72 ⟨n - 72, by omega⟩
  by_cases h84 : n < 96
  · exact (show 84 + (n-84) = n by omega) ▸ allFactsAt84 ⟨n - 84, by omega⟩
  by_cases h96 : n < 108
  · exact (show 96 + (n-96) = n by omega) ▸ allFactsAt96 ⟨n - 96, by omega⟩
  by_cases h108 : n < 120
  · exact (show 108 + (n-108) = n by omega) ▸ allFactsAt108 ⟨n - 108, by omega⟩
  by_cases h120 : n < 132
  · exact (show 120 + (n-120) = n by omega) ▸ allFactsAt120 ⟨n - 120, by omega⟩
  by_cases h132 : n < 144
  · exact (show 132 + (n-132) = n by omega) ▸ allFactsAt132 ⟨n - 132, by omega⟩
  by_cases h144 : n < 156
  · exact (show 144 + (n-144) = n by omega) ▸ allFactsAt144 ⟨n - 144, by omega⟩
  by_cases h156 : n < 168
  · exact (show 156 + (n-156) = n by omega) ▸ allFactsAt156 ⟨n - 156, by omega⟩
  by_cases h168 : n < 180
  · exact (show 168 + (n-168) = n by omega) ▸ allFactsAt168 ⟨n - 168, by omega⟩
  exact (show 180 + (n-180) = n by omega) ▸ allFactsAt180 ⟨n - 180, by omega⟩
private lemma reduce (i : I) (d : ℕ) (hd : d ∣ (7 * primeAt i) ^ 3) :
    U (7*primeAt i) ≡ result i [MOD d] := by
  change U _ % d = result i % d
  rw [← evalAll i, Nat.mod_mod_of_dvd _ hd]
private lemma classify (i : I) : let q := primeAt i; let n := 7*q
    U n ≡ 1 [MOD n] ∧ (first q ↔ q%49 ∈ squareResidues) ∧ (second q ↔ q=853) ∧
    (U n ≡ 1 [MOD n^2] ↔ q=853) ∧ localBlock 7 q ∧ localBlock q 7 := by
  let q := primeAt i; let n := 7*q
  have h := allFacts i.val (by omega) i.isLt
  change facts (Fin.ofNat 192 i.val) at h
  rw [show Fin.ofNat 192 i.val = i by apply Fin.ext; simp] at h
  have bound := (by decide +kernel : ∀ i : I, 7 < primeAt i) i
  have H (d : ℕ) (hd : d ∣ n^3) (pos : 1 < d) : U n ≡ 1 [MOD d] ↔ result i % d = 1 := by
    change U n % d = 1%d ↔ _
    rw [show U n % d = result i % d from reduce i d hd,Nat.mod_eq_of_lt pos]
  have dn : n ∣ n^3 := ⟨n^2,by ring⟩
  have l1 : 7*n ∣ n^3 := ⟨q*n,by dsimp [n]; ring⟩
  have l2 : q*n ∣ n^3 := ⟨7*n,by dsimp [n]; ring⟩
  have ds : n^2 ∣ n^3 := Nat.pow_dvd_pow n (by decide)
  have np : 1 < n := by dsimp [n,q]; omega
  refine ⟨(H n dn np).mpr h.1, (H (7*n) l1 (by omega)).trans h.2.1,
    (H (q*n) l2 (by dsimp [n,q]; nlinarith)).trans h.2.2.1,
    (H (n^2) ds (by nlinarith)).trans h.2.2.2.1, ?_, ?_⟩
  · exact ((reduce i 49 ⟨7*q^3,by change (7*q)^3 = _; ring⟩).mul_left (q^6)).trans h.2.2.2.2.1
  · unfold localBlock; rw [mul_comm q 7]
    exact ((reduce i (q^2) ⟨343*q,by change (7*q)^3 = _; ring⟩).mul_left (7^(q-1))).trans
      h.2.2.2.2.2
private def which (p : ℕ) : ℕ := ((#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,2,0,3,0,0,0,4,0,0,0,0,
    0,5,0,6,0,0,0,0,0,7,0,0,0,8,0,
    9,0,0,0,10,0,0,0,0,0,11,0,0,0,0,0,12,0,13,0,0,0,0,0,14,0,0,0,15,0,16,0,0,0,0,0,17,0,0,
    0,18,0,0,0,0,0,19,0,0,0,0,0,0,0,20,0,0,0,21,0,22,0,0,0,23,0,24,0,0,0,25,0,0,0,0,0,0,0,
    0,0,0,0,0,0,26,0,0,0,27,0,0,0,0,0,28,0,29,0,0,0,0,0,0,0,0,0,30,0,31,0,0,0,0,0,32,0,0,
    0,0,0,33,0,0,0,34,0,0,0,0,0,35,0,0,0,0,0,36,0,37,0,0,0,0,0,0,0,0,0,38,0,39,0,0,0,40,0,
    41,0,0,0,0,0,0,0,0,0,0,0,42,0,0,0,0,0,0,0,0,0,0,0,43,0,0,0,44,0,45,0,0,0,46,0,0,0,0,0,
    47,0,48,0,0,0,0,0,0,0,0,0,49,0,0,0,0,0,50,0,0,0,0,0,51,0,0,0,0,0,52,0,53,0,0,0,0,0,54,
    0,0,0,55,0,56,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,59,0,60,0,0,0,
    61,0,0,0,0,0,0,0,0,0,0,0,0,0,62,0,0,0,0,0,63,0,0,0,0,0,0,0,0,0,64,0,65,0,0,0,66,0,0,0,
    0,0,67,0,0,0,0,0,0,0,68,0,0,0,0,0,69,0,0,0,0,0,70,0,0,0,71,0,0,0,0,0,72,0,0,0,0,0,0,0,
    73,0,0,0,74,0,0,0,0,0,0,0,75,0,0,0,0,0,0,0,0,0,76,0,77,0,0,0,0,0,0,0,0,0,78,0,79,0,0,
    0,0,0,80,0,0,0,81,0,0,0,0,0,82,0,0,0,0,0,0,0,83,0,0,0,84,0,85,0,0,0,86,0,0,0,0,0,0,0,
    0,0,0,0,87,0,0,0,0,0,0,0,88,0,0,0,89,0,0,0,0,0,0,0,90,0,0,0,91,0,0,0,0,0,92,0,0,0,0,0,
    0,0,0,0,0,0,93,0,94,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,0,0,0,0,0,96,0,0,0,0,0,0,0,0,
    0,97,0,0,0,0,0,98,0,0,0,0,0,99,0,100,0,0,0,0,0,101,0,0,0,0,0,0,0,0,0,102,0,0,0,0,0,
    103,0,0,0,0,0,104,0,105,0,0,0,0,0,106,0,0,0,0,0,107,0,0,0,108,0,109,0,0,0,0,0,0,0,0,0,
    0,0,110,0,0,0,0,0,0,0,0,0,111,0,112,0,0,0,113,0,0,0,0,0,114,0,0,0,0,0,115,0,116,0,0,0,
    0,0,0,0,0,0,0,0,117,0,0,0,118,0,0,0,0,0,119,0,0,0,0,0,0,0,120,0,0,0,0,0,0,0,0,0,121,0,
    0,0,0,0,0,0,122,0,0,0,0,0,0,0,0,0,123,0,0,0,0,0,0,0,124,0,0,0,0,0,125,0,0,0,0,0,126,0,
    0,0,127,0,0,0,0,0,0,0,128,0,0,0,0,0,129,0,0,0,130,0,0,0,0,0,0,0,131,0,0,0,132,0,0,0,0,
    0,0,0,0,0,0,0,0,0,133,0,0,0,0,0,0,0,0,0,134,0,0,0,0,0,0,0,0,0,0,0,135,0,136,0,0,0,0,0,
    0,0,0,0,137,0,138,0,0,0,139,0,140,0,0,0,0,0,0,0,0,0,141,0,0,0,0,0,0,0,0,0,0,0,0,0,142,
    0,0,0,143,0,144,0,0,0,145,0,0,0,0,0,0,0,0,0,0,0,0,0,146,0,0,0,147,0,148,0,0,0,149,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,150,0,0,0,151,0,0,0,0,0,0,0,152,0,0,0,0,0,0,0,0,0,
    153,0,0,0,0,0,0,0,154,0,0,0,155,0,0,0,0,0,156,0,0,0,0,0,157,0,0,0,0,0,0,0,0,0,0,0,0,0,
    158,0,0,0,159,0,0,0,0,0,160,0,0,0,0,0,161,0,0,0,0,0,0,0,162,0,0,0,0,0,163,0,0,0,0,0,0,
    0,0,0,0,0,164,0,0,0,165,0,0,0,0,0,166,0,167,0,0,0,0,0,0,0,0,0,168,0,169,0,0,0,0,0,170,
    0,0,0,0,0,0,0,0,0,171,0,172,0,0,0,0,0,0,0,0,0,173,0,174,0,0,0,0,0,175,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,176,0,0,0,177,0,178,0,0,0,179,0,0,0,0,0,180,0,0,0,0,0,181,0,0,0,0,0,
    0,0,182,0,0,0,0,0,183,0,0,0,0,0,184,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,185,0,
    186,0,0,0,0,0,0,0,0,0,187,0,0,0,0,0,0,0,188,0,0,0,0,0,0,0,0,0,189,0,0,0,0,0,190,0,0,0,
    0,0,191,0,0,0,0,0,0,0] : Array ℕ).getD p 0)
private lemma covers (q : ℕ) (hp : q.Prime) (lo : 7 < q) (hi : q ≤ 1200) : ∃! i : I,
    primeAt i = q := by
  let i := Fin.ofNat 192 (which q)
  have h := (by decide +kernel : ∀ t : Fin 1201, 7 < t.val → fastPrime t.val = true →
    primeAt (Fin.ofNat 192 (which t.val)) = t.val) ⟨q,by omega⟩ lo ((prime_iff _ hi).mpr hp)
  have inj := (Fin.strictMono_iff_lt_succ.mpr (by decide +kernel :
    ∀ i : Fin 191, primeAt i.castSucc < primeAt i.succ)).injective
  exact ⟨i,h,fun j e => inj (e.trans h.symm)⟩
end ClarkWilson
open ClarkWilson

/-- **Lifts of the reduced residue product at seven times a prime.**
For each prime $7<q\le1200$, put $n=7q$ and let $U(n)$ be the product of all positive
integers less than $n$ and coprime to $n$. Then $U(n)\equiv1\pmod n$;
$U(n)\equiv1\pmod{7n}$ exactly when $q\equiv1,2,20,33,45,46\pmod{49}$;
$U(n)\equiv1\pmod{qn}$ exactly when $q=853$, and $U(n)\equiv1\pmod{n^2}$ exactly when $q=853$.
Among these 192 primes, 167 satisfy neither of the lifts modulo $7n$ and $qn$, 24 just the
first, none just the second, and one both. At $n=5971$ one has
$U(n)\equiv1+2166n^2\pmod{n^3}$, so $U(n)\not\equiv1\pmod{n^3}$. For $(l,r)=(7,q)$ or
$(q,7)$, $r^{l-1}U(lr)\equiv((l-1)!)^{r-1}\pmod{l^2}$.

Source: the higher congruences and the unique square-modulus lift in this range are derived
here. Gauss's result modulo $n$ is from J. B. Cosgrave and K. Dilcher, *Extensions of the
Gauss–Wilson theorem*, Integers 8 (2008), #A39, Theorem 1 (Gauss), (3), p. 2 (not read;
unverified), and from Pete L. Clark, *Number Theory: A Contemporary Introduction* (2018),
[Appendix B, §6, Theorems B.26–B.30, pp. 275–276](http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=276)
(not read; unverified). -/
public theorem lifts_of_the_reduced_residue_product_at_seven_times_a_prime :
    (∀ q : ℕ, q.Prime → 7 < q → q ≤ 1200 → ∃! i : I, primeAt i = q) ∧
    (∀ i : I, 7 < primeAt i ∧ primeAt i ≤ 1200 ∧ (primeAt i).Prime) ∧
    (∀ i : I, let q := primeAt i; let n := 7*q
      U n ≡ 1 [MOD n] ∧ (first q ↔ q%49 ∈ squareResidues) ∧ (second q ↔ q=853) ∧
      (U n ≡ 1 [MOD n^2] ↔ q=853) ∧ localBlock 7 q ∧ localBlock q 7) ∧
    Nat.card {i : I // ¬first (primeAt i) ∧ ¬second (primeAt i)} = 167 ∧
    Nat.card {i : I // first (primeAt i) ∧ ¬second (primeAt i)} = 24 ∧
    Nat.card {i : I // ¬first (primeAt i) ∧ second (primeAt i)} = 0 ∧
    Nat.card {i : I // first (primeAt i) ∧ second (primeAt i)} = 1 ∧
    U 5971 ≡ 1+2166*5971^2 [MOD 5971^3] ∧ ¬U 5971 ≡ 1 [MOD 5971^3] := by
  refine ⟨covers,fun i => ⟨(by decide +kernel : ∀ i : I, 7 < primeAt i) i,
    (by decide +kernel : ∀ i : I, primeAt i ≤ 1200) i,primeAtPrime i⟩,classify,?_⟩
  have E (i : I) := (classify i).2.1; have F (i : I) := (classify i).2.2.1
  simp_rw [E,F]; have x := evalAll (142 : I)
  have q853 : primeAt 142 = 853 := by decide +kernel
  have v853 : result 142 = 77224053607 := by decide +kernel
  rw [q853,v853] at x
  have eq : 7*853 = 5971 := by decide
  rw [eq] at x
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [Nat.card_eq_fintype_card,Fintype.card_subtype]; decide +kernel
  · rw [Nat.card_eq_fintype_card,Fintype.card_subtype]; decide +kernel
  · rw [Nat.card_eq_fintype_card,Fintype.card_subtype]; decide +kernel
  · rw [Nat.card_eq_fintype_card,Fintype.card_subtype]; decide +kernel
  · exact x.trans (by decide +kernel)
  · change ¬ U 5971 % (5971^3) = _; rw [x]; decide +kernel
end MetaMathlibExt
