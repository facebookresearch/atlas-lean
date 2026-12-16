/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.Digits
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # The four local digit expansions of seventy-seven eighteenths -/

namespace MetaMathlibExt
open PadicInt

local instance ssefpdsInst1 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance ssefpdsInst2 : Fact (Nat.Prime 7) := ⟨by decide⟩
private lemma shift {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]} {d : ℕ} (hd : d < p) (h : a = d + p * b) :
    a.padicDigit 0=d ∧ ∀ n, a.padicDigit (n+1)=b.padicDigit n := by
  have aux (n : ℕ) : a.appr (n+1)=d+p*b.appr n := by
    have ht := b.appr_lt n
    have H : d+p*b.appr n < p^(n+1) := by
      have H := Nat.mul_le_mul_left p (show b.appr n + 1 ≤ p^n by omega)
      rw [pow_succ]; nlinarith only [hd,H]
    have HE := zmod_congr_of_sub_mem_span (n+1) a _ (d+p*b.appr n) (a.appr_spec _) (by
      rw [Ideal.mem_span_singleton]; obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (b.appr_spec n)
      refine ⟨c,?_⟩; rw [h,pow_succ]; push_cast; linear_combination (p:ℤ_[p])*hc)
    have HH := congrArg ZMod.val HE
    simpa only [ZMod.val_natCast_of_lt H,ZMod.val_natCast_of_lt (a.appr_lt _)] using HH
  constructor
  · simpa [PadicInt.padicDigit,PadicInt.appr] using aux 0
  · intro n; have ha := a.appr_succ_eq (n+1); have hb := b.appr_succ_eq n
    rw [aux,aux,hb,pow_succ] at ha
    apply Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos _ : 0 < p^n)
    apply Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos
    nlinarith only [ha]


private lemma stream (p den : ℕ) [Fact p.Prime] (hd : p.Coprime den) (num : ℕ → ℤ)
    (d : ℕ → ℕ) (bound : ∀ n, d n < p) (step : ∀ n, num n = den * (d n : ℤ) + p * num (n + 1)) :
    ∃ a : ℤ_[p], den * a = num 0 ∧ ∀ n, a.padicDigit n = d n := by
  obtain ⟨w,hw⟩ := isUnit_iff.mpr (norm_natCast_eq_one_iff.mpr hd)
  let u : ℤ_[p] := ↑w⁻¹
  have U : (den:ℤ_[p])*u=1 := hw ▸ w.mul_inv
  let a (i : ℕ) := (num i:ℤ_[p])*u
  have S (i : ℕ) : a i = d i + p * a (i+1) := by
    have H := congrArg (fun z : ℤ ↦ (z:ℤ_[p])) (step i); push_cast at H
    dsimp [a]; linear_combination u*H+(d i:ℤ_[p])*U
  have D (i n : ℕ) : (a i).padicDigit n=d (i+n) := by
    induction n generalizing i with
    | zero => simpa using (shift (bound i) (S i)).1
    | succ n ih => rw [(shift (bound i) (S i)).2,ih]; congr 1; omega
  refine ⟨a 0,?_,fun n ↦ by simpa using D 0 n⟩; dsimp [a]; linear_combination (num 0:ℤ_[p])*U

private def ix2 (n : ℕ) : Fin 11 :=
  if h : n < 5 then ⟨n,by omega⟩ else ⟨5+(n-5)%6,by omega⟩
private def rem2 : Fin 11 → ℤ := ![34,17,4,2,1,-4,-2,-1,-5,-7,-8]
private def dig2 : Fin 11 → ℕ := ![0,1,0,0,1,0,0,1,1,1,0]
private lemma case2 : ∃ a : ℤ_[2], 9*a=34 ∧ ∀ n, a.padicDigit n=dig2 (ix2 n) := by
  let next (x : Fin 11) : Fin 11 := if h : x.val+1<11 then ⟨x.val+1,h⟩ else 5
  have I (n : ℕ) : ix2 (n+1)=next (ix2 n) := by
    by_cases h : n<5
    · interval_cases n <;> decide +kernel
    · have hn : ¬n+1<5 := by omega
      have E : n+1-5=(n-5)+1 := by omega
      apply Fin.ext; simp only [ix2,dite_eq_right h,dite_eq_right hn,next,E]
      split_ifs with g <;> dsimp at * <;> omega
  have H : ∀ i : Fin 11, rem2 i=9*(dig2 i:ℤ)+2*rem2 (next i) := by decide +kernel
  have L := stream 2 9 (by decide) (fun n ↦ rem2 (ix2 n)) (fun n ↦ dig2 (ix2 n))
    (fun n ↦ (show ∀ i, dig2 i<2 by decide +kernel) _) (fun n ↦ by rw [I]; exact H _)
  exact L

private def ix3 (n : ℕ) : Fin 3 :=
  if h : n < 2 then ⟨n,by omega⟩ else ⟨2+(n-2)%1,by omega⟩
private def rem3 : Fin 3 → ℤ := ![7,1,-1]
private def dig3 : Fin 3 → ℕ := ![2,2,1]
private lemma case3 : ∃ a : ℤ_[3], 2*a=7 ∧ ∀ n, a.padicDigit n=dig3 (ix3 n) := by
  let next (x : Fin 3) : Fin 3 := if h : x.val+1<3 then ⟨x.val+1,h⟩ else 2
  have I (n : ℕ) : ix3 (n+1)=next (ix3 n) := by
    by_cases h : n<2
    · interval_cases n <;> decide +kernel
    · have hn : ¬n+1<2 := by omega
      have E : n+1-2=(n-2)+1 := by omega
      apply Fin.ext; simp only [ix3,dite_eq_right h,dite_eq_right hn,next,E]
      split_ifs with g <;> dsimp at * <;> omega
  have H : ∀ i : Fin 3, rem3 i=2*(dig3 i:ℤ)+3*rem3 (next i) := by decide +kernel
  have L := stream 3 2 (by decide) (fun n ↦ rem3 (ix3 n)) (fun n ↦ dig3 (ix3 n))
    (fun n ↦ (show ∀ i, dig3 i<3 by decide +kernel) _) (fun n ↦ by rw [I]; exact H _)
  exact L

private def ix5 (n : ℕ) : Fin 8 :=
  if h : n < 2 then ⟨n,by omega⟩ else ⟨2+(n-2)%6,by omega⟩
private def rem5 : Fin 8 → ℤ := ![77,1,-7,-5,-1,-11,-13,-17]
private def dig5 : Fin 8 → ℕ := ![4,2,1,0,3,3,4,1]
private lemma case5 : ∃ a : ℤ_[5], 18*a=77 ∧ ∀ n, a.padicDigit n=dig5 (ix5 n) := by
  let next (x : Fin 8) : Fin 8 := if h : x.val+1<8 then ⟨x.val+1,h⟩ else 2
  have I (n : ℕ) : ix5 (n+1)=next (ix5 n) := by
    by_cases h : n<2
    · interval_cases n <;> decide +kernel
    · have hn : ¬n+1<2 := by omega
      have E : n+1-2=(n-2)+1 := by omega
      apply Fin.ext; simp only [ix5,dite_eq_right h,dite_eq_right hn,next,E]
      split_ifs with g <;> dsimp at * <;> omega
  have H : ∀ i : Fin 8, rem5 i=18*(dig5 i:ℤ)+5*rem5 (next i) := by decide +kernel
  have L := stream 5 18 (by decide) (fun n ↦ rem5 (ix5 n)) (fun n ↦ dig5 (ix5 n))
    (fun n ↦ (show ∀ i, dig5 i<5 by decide +kernel) _) (fun n ↦ by rw [I]; exact H _)
  exact L

private def ix7 (n : ℕ) : Fin 5 :=
  if h : n < 2 then ⟨n,by omega⟩ else ⟨2+(n-2)%3,by omega⟩
private def rem7 : Fin 5 → ℤ := ![77,11,-1,-13,-7]
private def dig7 : Fin 5 → ℕ := ![0,1,5,2,0]
private lemma case7 : ∃ a : ℤ_[7], 18*a=77 ∧ ∀ n, a.padicDigit n=dig7 (ix7 n) := by
  let next (x : Fin 5) : Fin 5 := if h : x.val+1<5 then ⟨x.val+1,h⟩ else 2
  have I (n : ℕ) : ix7 (n+1)=next (ix7 n) := by
    by_cases h : n<2
    · interval_cases n <;> decide +kernel
    · have hn : ¬n+1<2 := by omega
      have E : n+1-2=(n-2)+1 := by omega
      apply Fin.ext; simp only [ix7,dite_eq_right h,dite_eq_right hn,next,E]
      split_ifs with g <;> dsimp at * <;> omega
  have H : ∀ i : Fin 5, rem7 i=18*(dig7 i:ℤ)+7*rem7 (next i) := by decide +kernel
  have L := stream 7 18 (by decide) (fun n ↦ rem7 (ix7 n)) (fun n ↦ dig7 (ix7 n))
    (fun n ↦ (show ∀ i, dig7 i<7 by decide +kernel) _) (fun n ↦ by rw [I]; exact H _)
  exact L

/-- **Four local digit expansions of seventy-seven eighteenths.**
Read each stream from the units place upwards, with the parenthesized block repeating.
At 2 the fractional part is $1/2$ and the rest is `01001(001110)`; at 3 the fractional part
is $1/9+2/3$ and the rest is `22(1)`. At 5 and 7 the number is integral and the streams
are `42(103341)` and `01(520)`, respectively.

Source: K. Conrad, [*The p-adic expansion of rational numbers*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/rationalsinQp.pdf),
Example 4.1, pp. 6–7. -/
public theorem seventy_seven_eighteenths_four_padic_digit_streams
    : letI : Fact (Nat.Prime 5) := ⟨by decide⟩
      letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∃ a : ℤ_[2], 9 * a = 34 ∧ ∀ n, a.padicDigit n =
      ![0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0] (if h : n < 5 then (⟨n, by omega⟩ : Fin 11)
        else ⟨5 + (n - 5) % 6, by omega⟩)) ∧
    (∃ a : ℤ_[3], 2 * a = 7 ∧ ∀ n, a.padicDigit n =
      ![2, 2, 1] (if h : n < 2 then (⟨n, by omega⟩ : Fin 3)
        else ⟨2 + (n - 2) % 1, by omega⟩)) ∧
    (∃ a : ℤ_[5], 18 * a = 77 ∧ ∀ n, a.padicDigit n =
      ![4, 2, 1, 0, 3, 3, 4, 1] (if h : n < 2 then (⟨n, by omega⟩ : Fin 8)
        else ⟨2 + (n - 2) % 6, by omega⟩)) ∧
    (∃ a : ℤ_[7], 18 * a = 77 ∧ ∀ n, a.padicDigit n =
      ![0, 1, 5, 2, 0] (if h : n < 2 then (⟨n, by omega⟩ : Fin 5)
        else ⟨2 + (n - 2) % 3, by omega⟩)) := by
  exact ⟨case2,case3,case5,case7⟩

end MetaMathlibExt
