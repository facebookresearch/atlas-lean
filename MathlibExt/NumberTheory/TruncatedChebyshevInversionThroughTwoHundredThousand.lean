/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ElkiesThreeTerms
open Finset Nat
public def extra (e : ℕ) := e - e/2 - e/3 - 1
public def small : Finset ℕ := {2,3,5,7,11}
public def value (n : ℕ) := ∏ p ∈ small, p ^ extra (p.log n)
public def denominator (n : ℕ) := primorial n * lcmUpto ((2 : ℕ).nthRoot n) * lcmUpto
    ((3 : ℕ).nthRoot n)
public def residual (n : ℕ) : ℚ := (lcmUpto n : ℚ) / denominator n
private lemma rootLog (p n k : ℕ) (hp : 1 < p) (hn : 0 < n) (hk : 0 < k) :
    p.log (k.nthRoot n) = p.log n / k := by
  have pos : 1 ≤ k.nthRoot n := (Nat.le_nthRoot_iff hk.ne').mpr (by simpa using
    (show 1 ≤ n by omega))
  apply Nat.le_antisymm
  · apply (Nat.le_div_iff_mul_le hk).mpr; apply (le_log_iff_pow_le hp hn.ne').mpr
    rw [pow_mul]; exact (Nat.le_nthRoot_iff hk.ne').mp (Nat.pow_log_le_self _ (by omega))
  · apply (le_log_iff_pow_le hp (by omega)).mpr; apply (Nat.le_nthRoot_iff hk.ne').mpr
    rw [← pow_mul]; apply (le_log_iff_pow_le hp hn.ne').mp; exact Nat.div_mul_le_self _ _
private lemma rootLe (k n : ℕ) (hk : 0 < k) : k.nthRoot n ≤ n := by
  by_contra! h
  have e := (Nat.le_nthRoot_iff hk.ne').mp h
  change (n+1)^k ≤ n at e
  have g : n+1 ≤ (n+1)^k := Nat.le_self_pow hk.ne' _
  omega
private lemma support (p n : ℕ) (hp : p.Prime) (hn : n ≤ 200000) (h : p ∉ small) :
    extra (p.log n) = 0 := by
  have big : 13 ≤ p := by
    by_contra! lt
    exact h ((by decide : ∀ t : Fin 13, t.val.Prime → t.val ∈ small) ⟨p,lt⟩ hp)
  have e : p.log n < 5 := by
    by_cases z : n = 0
    · simp [z]
    apply Nat.log_lt_of_lt_pow z
    exact lt_of_le_of_lt hn (lt_of_lt_of_le (by decide : 200000 < 13^5) (Nat.pow_le_pow_left big 5))
  unfold extra; omega
private lemma eqProduct (n : ℕ) (hn : 0 < n) (bd : n ≤ 200000) :
    lcmUpto n = denominator n * value n := by
  let S := n.primesLE ∪ small
  have ps (p : ℕ) (h : p ∈ S) : p.Prime := by
    rcases mem_union.mp h with h|h
    · exact Nat.prime_of_mem_primesLE h
    · exact (by decide : ∀ p ∈ small, Nat.Prime p) p h
  have sub (k : ℕ) (h : k ≤ n) : k.primesLE ⊆ S := fun p hp => mem_union_left _
    (Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans h, Nat.prime_of_mem_primesLE hp⟩)
  have L (k : ℕ) (hk : k ≤ n) : lcmUpto k = ∏ p ∈ S, p ^ p.log k := by
    rw [Nat.lcmUpto_eq_prod_pow_log]; apply prod_subset (sub k hk)
    intro p h notin; rw [Nat.log_of_lt, pow_zero]
    by_contra! le; exact notin (Nat.mem_primesLE.mpr ⟨le, ps p h⟩)
  have A : primorial n = ∏ p ∈ S, if p ≤ n then p else 1 := by
    rw [prod_ite]; simp only [prod_const_one, mul_one]; unfold primorial
    rw [← Nat.primesLE_eq_filter_range]; congr 1; ext p; simp only [mem_filter, Nat.mem_primesLE]
    exact ⟨fun e => ⟨sub n le_rfl (Nat.mem_primesLE.mpr e),e.1⟩, fun e => ⟨e.2,ps _ e.1⟩⟩
  have V : value n = ∏ p ∈ S, p ^ extra (p.log n) := by
    apply prod_subset (subset_union_right : small ⊆ S); intro p h h0
    rw [support p n (ps _ h) bd h0, pow_zero]
  unfold denominator
  rw [L n le_rfl, A, L _ (rootLe 2 n (by decide)), L _ (rootLe 3 n (by decide)), V]
  simp only [←prod_mul_distrib]; apply prod_congr rfl; intro p hp
  have prime := (ps p hp).one_lt
  rw [rootLog _ _ _ prime hn (by decide : 0 < 2), rootLog _ _ _ prime hn (by decide : 0 < 3)]
  by_cases le : p ≤ n
  · rw [ite_eq_left le]
    have pos := Nat.log_pos prime le
    have e : p.log n = 1 + p.log n / 2 + p.log n / 3 + extra (p.log n) := by unfold extra; omega
    conv_lhs => rw [e]; simp only [pow_add,pow_one]
  · simp [le, Nat.log_of_lt (Nat.lt_of_not_ge le),extra]
private abbrev I := Fin 47
private def low : I → ℕ := ![1, 2, 3, 4, 5, 7, 8, 9, 11, 16, 25, 27, 32, 49, 64, 81, 121, 125,
    128, 243, 256, 343, 512, 625, 729, 1024, 1331, 2048, 2187, 2401, 3125, 4096, 6561, 8192,
      14641, 15625, 16384, 16807, 19683, 32768, 59049, 65536, 78125, 117649, 131072, 161051, 177147]
private def high : I → ℕ := ![1, 2, 3, 4, 6, 7, 8, 10, 15, 24, 26, 31, 48, 63, 80, 120, 124,
    127, 242, 255, 342, 511, 624, 728, 1023, 1330, 2047, 2186, 2400, 3124, 4095, 6560, 8191,
      14640, 15624, 16383, 16806, 19682, 32767, 59048, 65535, 78124, 117648, 131071, 161050,
      177146, 200000]
public def answer (n : ℕ) : ℕ :=
  if n < 32 then 1 else
  if n < 64 then 2 else
  if n < 128 then 1 else
  if n < 243 then 2 else
  if n < 729 then 6 else
  if n < 2048 then 2 else
  if n < 2187 then 4 else
  if n < 3125 then 12 else
  if n < 4096 then 60 else
  if n < 8192 then 30 else
  if n < 15625 then 60 else
  if n < 16807 then 12 else
  if n < 78125 then 84 else
  if n < 117649 then 420 else
  if n < 131072 then 60 else
  if n < 161051 then 120 else
  if n < 177147 then 1320 else
  3960
private lemma window (n : ℕ) (lo : 0 < n) (hi : n ≤ 200000) : ∃ i : I, low i ≤ n ∧ n ≤ high i := by
  by_cases h0 : n ≤ 1
  · exact ⟨0, (show 1 ≤ n by omega), (show n ≤ 1 by omega)⟩
  by_cases h1 : n ≤ 2
  · exact ⟨1, (show 2 ≤ n by omega), (show n ≤ 2 by omega)⟩
  by_cases h2 : n ≤ 3
  · exact ⟨2, (show 3 ≤ n by omega), (show n ≤ 3 by omega)⟩
  by_cases h3 : n ≤ 4
  · exact ⟨3, (show 4 ≤ n by omega), (show n ≤ 4 by omega)⟩
  by_cases h4 : n ≤ 6
  · exact ⟨4, (show 5 ≤ n by omega), (show n ≤ 6 by omega)⟩
  by_cases h5 : n ≤ 7
  · exact ⟨5, (show 7 ≤ n by omega), (show n ≤ 7 by omega)⟩
  by_cases h6 : n ≤ 8
  · exact ⟨6, (show 8 ≤ n by omega), (show n ≤ 8 by omega)⟩
  by_cases h7 : n ≤ 10
  · exact ⟨7, (show 9 ≤ n by omega), (show n ≤ 10 by omega)⟩
  by_cases h8 : n ≤ 15
  · exact ⟨8, (show 11 ≤ n by omega), (show n ≤ 15 by omega)⟩
  by_cases h9 : n ≤ 24
  · exact ⟨9, (show 16 ≤ n by omega), (show n ≤ 24 by omega)⟩
  by_cases h10 : n ≤ 26
  · exact ⟨10, (show 25 ≤ n by omega), (show n ≤ 26 by omega)⟩
  by_cases h11 : n ≤ 31
  · exact ⟨11, (show 27 ≤ n by omega), (show n ≤ 31 by omega)⟩
  by_cases h12 : n ≤ 48
  · exact ⟨12, (show 32 ≤ n by omega), (show n ≤ 48 by omega)⟩
  by_cases h13 : n ≤ 63
  · exact ⟨13, (show 49 ≤ n by omega), (show n ≤ 63 by omega)⟩
  by_cases h14 : n ≤ 80
  · exact ⟨14, (show 64 ≤ n by omega), (show n ≤ 80 by omega)⟩
  by_cases h15 : n ≤ 120
  · exact ⟨15, (show 81 ≤ n by omega), (show n ≤ 120 by omega)⟩
  by_cases h16 : n ≤ 124
  · exact ⟨16, (show 121 ≤ n by omega), (show n ≤ 124 by omega)⟩
  by_cases h17 : n ≤ 127
  · exact ⟨17, (show 125 ≤ n by omega), (show n ≤ 127 by omega)⟩
  by_cases h18 : n ≤ 242
  · exact ⟨18, (show 128 ≤ n by omega), (show n ≤ 242 by omega)⟩
  by_cases h19 : n ≤ 255
  · exact ⟨19, (show 243 ≤ n by omega), (show n ≤ 255 by omega)⟩
  by_cases h20 : n ≤ 342
  · exact ⟨20, (show 256 ≤ n by omega), (show n ≤ 342 by omega)⟩
  by_cases h21 : n ≤ 511
  · exact ⟨21, (show 343 ≤ n by omega), (show n ≤ 511 by omega)⟩
  by_cases h22 : n ≤ 624
  · exact ⟨22, (show 512 ≤ n by omega), (show n ≤ 624 by omega)⟩
  by_cases h23 : n ≤ 728
  · exact ⟨23, (show 625 ≤ n by omega), (show n ≤ 728 by omega)⟩
  by_cases h24 : n ≤ 1023
  · exact ⟨24, (show 729 ≤ n by omega), (show n ≤ 1023 by omega)⟩
  by_cases h25 : n ≤ 1330
  · exact ⟨25, (show 1024 ≤ n by omega), (show n ≤ 1330 by omega)⟩
  by_cases h26 : n ≤ 2047
  · exact ⟨26, (show 1331 ≤ n by omega), (show n ≤ 2047 by omega)⟩
  by_cases h27 : n ≤ 2186
  · exact ⟨27, (show 2048 ≤ n by omega), (show n ≤ 2186 by omega)⟩
  by_cases h28 : n ≤ 2400
  · exact ⟨28, (show 2187 ≤ n by omega), (show n ≤ 2400 by omega)⟩
  by_cases h29 : n ≤ 3124
  · exact ⟨29, (show 2401 ≤ n by omega), (show n ≤ 3124 by omega)⟩
  by_cases h30 : n ≤ 4095
  · exact ⟨30, (show 3125 ≤ n by omega), (show n ≤ 4095 by omega)⟩
  by_cases h31 : n ≤ 6560
  · exact ⟨31, (show 4096 ≤ n by omega), (show n ≤ 6560 by omega)⟩
  by_cases h32 : n ≤ 8191
  · exact ⟨32, (show 6561 ≤ n by omega), (show n ≤ 8191 by omega)⟩
  by_cases h33 : n ≤ 14640
  · exact ⟨33, (show 8192 ≤ n by omega), (show n ≤ 14640 by omega)⟩
  by_cases h34 : n ≤ 15624
  · exact ⟨34, (show 14641 ≤ n by omega), (show n ≤ 15624 by omega)⟩
  by_cases h35 : n ≤ 16383
  · exact ⟨35, (show 15625 ≤ n by omega), (show n ≤ 16383 by omega)⟩
  by_cases h36 : n ≤ 16806
  · exact ⟨36, (show 16384 ≤ n by omega), (show n ≤ 16806 by omega)⟩
  by_cases h37 : n ≤ 19682
  · exact ⟨37, (show 16807 ≤ n by omega), (show n ≤ 19682 by omega)⟩
  by_cases h38 : n ≤ 32767
  · exact ⟨38, (show 19683 ≤ n by omega), (show n ≤ 32767 by omega)⟩
  by_cases h39 : n ≤ 59048
  · exact ⟨39, (show 32768 ≤ n by omega), (show n ≤ 59048 by omega)⟩
  by_cases h40 : n ≤ 65535
  · exact ⟨40, (show 59049 ≤ n by omega), (show n ≤ 65535 by omega)⟩
  by_cases h41 : n ≤ 78124
  · exact ⟨41, (show 65536 ≤ n by omega), (show n ≤ 78124 by omega)⟩
  by_cases h42 : n ≤ 117648
  · exact ⟨42, (show 78125 ≤ n by omega), (show n ≤ 117648 by omega)⟩
  by_cases h43 : n ≤ 131071
  · exact ⟨43, (show 117649 ≤ n by omega), (show n ≤ 131071 by omega)⟩
  by_cases h44 : n ≤ 161050
  · exact ⟨44, (show 131072 ≤ n by omega), (show n ≤ 161050 by omega)⟩
  by_cases h45 : n ≤ 177146
  · exact ⟨45, (show 161051 ≤ n by omega), (show n ≤ 177146 by omega)⟩
  exact ⟨46, (show 177147 ≤ n by omega), (show n ≤ 200000 by omega)⟩
private lemma monoA (n m : ℕ) (i : I) (h1 : low i ≤ n) (h2 : n ≤ high i)
    (e : low i ≤ m ∧ m ≤ high i) : answer n = answer m := by
  have same (v : ℕ) (law : high i < v ∨ v ≤ low i) : (n < v) = (m < v) := by
    apply propext; omega
  have h0 := same 32 ((by decide : ∀ i : I, high i < 32 ∨ 32 ≤ low i) i)
  have h1 := same 64 ((by decide : ∀ i : I, high i < 64 ∨ 64 ≤ low i) i)
  have h2 := same 128 ((by decide : ∀ i : I, high i < 128 ∨ 128 ≤ low i) i)
  have h3 := same 243 ((by decide : ∀ i : I, high i < 243 ∨ 243 ≤ low i) i)
  have h4 := same 729 ((by decide : ∀ i : I, high i < 729 ∨ 729 ≤ low i) i)
  have h5 := same 2048 ((by decide : ∀ i : I, high i < 2048 ∨ 2048 ≤ low i) i)
  have h6 := same 2187 ((by decide : ∀ i : I, high i < 2187 ∨ 2187 ≤ low i) i)
  have h7 := same 3125 ((by decide : ∀ i : I, high i < 3125 ∨ 3125 ≤ low i) i)
  have h8 := same 4096 ((by decide : ∀ i : I, high i < 4096 ∨ 4096 ≤ low i) i)
  have h9 := same 8192 ((by decide : ∀ i : I, high i < 8192 ∨ 8192 ≤ low i) i)
  have h10 := same 15625 ((by decide : ∀ i : I, high i < 15625 ∨ 15625 ≤ low i) i)
  have h11 := same 16807 ((by decide : ∀ i : I, high i < 16807 ∨ 16807 ≤ low i) i)
  have h12 := same 78125 ((by decide : ∀ i : I, high i < 78125 ∨ 78125 ≤ low i) i)
  have h13 := same 117649 ((by decide : ∀ i : I, high i < 117649 ∨ 117649 ≤ low i) i)
  have h14 := same 131072 ((by decide : ∀ i : I, high i < 131072 ∨ 131072 ≤ low i) i)
  have h15 := same 161051 ((by decide : ∀ i : I, high i < 161051 ∨ 161051 ≤ low i) i)
  have h16 := same 177147 ((by decide : ∀ i : I, high i < 177147 ∨ 177147 ≤ low i) i)
  unfold answer
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private lemma valueEq (n : ℕ) (lo : 0 < n) (hi : n ≤ 200000) : value n = answer n := by
  obtain ⟨i,l,h⟩ := window n lo hi
  have e : value n = value (low i) := by
    apply prod_congr rfl; intro p hp
    have t := (by decide +kernel : ∀ (i : I), ∀ p ∈ small, p.log (low i) = p.log (high i)) i p hp
    have lower := Nat.log_monotone (b := p) l; have upper := Nat.log_monotone (b := p) h
    rw [show p.log n = p.log (low i) by omega]
  rw [e, (by decide +kernel : ∀ i : I, value (low i) = answer (low i)) i]
  exact (monoA n _ i l h ⟨le_rfl,l.trans h⟩).symm
end ElkiesThreeTerms
open ElkiesThreeTerms

/-- **Three terms of Chebyshev inversion through two hundred thousand.**
Let $L(n)=\operatorname{lcm}(1,\ldots,n)$ and $P(n)=\prod_{p\le n}p$ over primes.
For $1\le n\le200000$, divide $L(n)$ by $P(n)L(\lfloor\sqrt n\rfloor)L(\lfloor\sqrt[3]n\rfloor)$.
The result is a positive integer; the exponent contributed by $p\le n$ is
$e-\lfloor e/2\rfloor-\lfloor e/3\rfloor-1$, where $p^e\le n<p^{e+1}$. Only $2,3,5,7,11$
can contribute. The value is 1 exactly on $[1,31]$ and $[64,127]$ and has maximum 3960 exactly
on $[177147,200000]$. Its successive new values from 32 onward are
$2,1,2,6,2,4,12,60,30,60,12,84,420,60,120,1320,3960$. Möbius inversion of the prime-power
contribution is posed as an exercise in Elkies; the finite three-term residual is derived here.

Source: Noam Elkies, *Čebyšev (and von Mangoldt and Stirling)*,
[Exercise 6, p. 6](https://people.math.harvard.edu/~elkies/M229.20/chebi.pdf#page=6). -/
public theorem three_terms_of_chebyshev_inversion_through_two_hundred_thousand :
    ∀ n : ℕ, 0 < n → n ≤ 200000 →
      Nat.lcmUpto n = denominator n * value n ∧ ElkiesThreeTerms.residual n = (answer n : ℚ) ∧
      0 < answer n ∧ answer n ≤ 3960 ∧
      (answer n = 1 ↔ n ≤ 31 ∨ 64 ≤ n ∧ n ≤ 127) ∧
      (answer n = 3960 ↔ 177147 ≤ n) ∧
      ∀ p : ℕ, p.Prime → p ∉ small → extra (p.log n) = 0 := by
  intro n hn bd; have e := eqProduct n hn bd; have v := valueEq n hn bd
  refine ⟨e, ?_, ?_⟩
  · have h : denominator n ≠ 0 := by
      unfold denominator
      exact mul_ne_zero (mul_ne_zero (primorial_pos _).ne' (Nat.lcmUpto_ne_zero _))
        (Nat.lcmUpto_ne_zero _)
    unfold ElkiesThreeTerms.residual; rw [e, Nat.cast_mul, v]; field_simp
  · obtain ⟨i,l,h⟩ := window n hn bd
    rw [monoA n (low i) i l h ⟨le_rfl, l.trans h⟩]
    have A := (by decide +kernel : ∀ i : I, 0 < answer (low i) ∧ answer (low i) ≤ 3960 ∧
      (answer (low i) = 1 → high i ≤ 31 ∨ 64 ≤ low i ∧ high i ≤ 127) ∧
      (answer (low i) ≠ 1 → 31 < low i ∧ (high i < 64 ∨ 127 < low i)) ∧
      (answer (low i) = 3960 → 177147 ≤ low i) ∧
      (answer (low i) ≠ 3960 → high i < 177147)) i
    exact ⟨A.1, A.2.1, by omega, by omega, fun p hp h => support p n hp bd h⟩
end MetaMathlibExt
