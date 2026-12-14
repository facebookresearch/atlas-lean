/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.GCD
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Find sharp height distortion for conjugated squaring -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def size (u v : ℤ) : ℕ :=
  max u.natAbs v.natAbs

private def ht (u v : ℤ) : ℕ :=
  size u v / Int.gcd u v

private def lin (P : ℤ × ℤ) : ℤ × ℤ :=
  (6 * P.1 + P.2, P.1 + 6 * P.2)

private def K (P : ℤ × ℤ) : ℕ :=
  ht (lin P).1 (lin P).2

private def G (P : ℤ × ℤ) : ℤ × ℤ :=
  let (a, b) := lin P;
  (6 * a ^ 2 - b ^ 2, 6 * b ^ 2 - a ^ 2)

private def B (i : Fin 4) : ℕ :=
  ![35, 70, 140, 280] i

private def normed (x y : ℤ) : Bool :=
  decide (Int.gcd x y = 1 ∧ (0 < y ∨ x = 1 ∧ y = 0))

private def slope (x y : ℤ) : ℚ :=
  (K (x, y) : ℚ) / (size x y : ℚ)

private def lo (i : Fin 4) : ℚ :=
  (((![5, 10, 20, 40] i : ℕ) : ℚ)) / (((![34, 69, 139, 279] i : ℕ) : ℚ))

private def hi (i : Fin 4) : ℚ :=
  (((![244, 489, 979, 1959] i : ℕ) : ℚ)) / (B i : ℚ)

private def minPt (i : Fin 4) (x y : ℤ) : Prop :=
  (x = 1 - (B i : ℤ) ∧ y = (B i : ℤ) - 6) ∨ (x = 6 - (B i : ℤ) ∧ y = (B i : ℤ) - 1)

private def maxPt (i : Fin 4) (x y : ℤ) : Prop :=
  (x = (B i : ℤ) ∧ y = (B i : ℤ) - 1) ∨ (y = (B i : ℤ) ∧ x = (B i : ℤ) - 1)

private def rowD (i : Fin 4) (y : ℕ) : ℕ :=
  ((List.range (2 * B i + 1)).filter
      (fun a ↦
        let x : ℤ := (a : ℤ) - (B i : ℤ);
        normed x y && decide (K (x, y) < size x y))).length

private def drops (i : Fin 4) : ℕ :=
  ((List.range (B i + 1)).map (rowD i)).sum

private theorem homH (a b t : ℤ) (ht0 : t ≠ 0) : ht (t * a) (t * b) = ht a b := by
  unfold ht size; rw [Int.gcd_mul_left, Int.natAbs_mul, Int.natAbs_mul];
  rw [← mul_max_of_nonneg _ _ (Nat.zero_le _)];
  exact Nat.mul_div_mul_left _ _ (Int.natAbs_pos.mpr ht0)

private theorem squareH (a b : ℤ) : ht (a ^ 2) (b ^ 2) = (ht a b) ^ 2 := by
  unfold ht size; simp only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_pow, ← max_pow]
  let u := a.natAbs; let v := b.natAbs; let d := u.gcd v
  by_cases hd : d = 0
  · obtain ⟨hu, hv⟩ := Nat.gcd_eq_zero_iff.mp hd; change u = 0 at hu; change v = 0 at hv;
    change (max u v) ^ 2 / (u ^ 2).gcd (v ^ 2) = ((max u v) / u.gcd v) ^ 2; rw [hu, hv];
    decide
  · have hu := Nat.gcd_dvd_left u v; have hv := Nat.gcd_dvd_right u v
    have eq (c : ℕ) (hc : d ∣ c) : c = d * (c / d) := by
      rw [Nat.mul_comm, Nat.div_mul_cancel hc]
    have cop : (u / d).Coprime (v / d) := by
      by_cases h : u = 0
      · have vpos : v ≠ 0 := by intro hv; apply hd; change u.gcd v = 0; rw [h, hv]; rfl
        change (u / u.gcd v).Coprime (v / u.gcd v);
        simp [h, Nat.div_self (show 0 < v by omega)]
      · exact Nat.gcd_div_gcd_div_gcd_of_pos_left (by omega)
    have g : (u ^ 2).gcd (v ^ 2) = d ^ 2 := by
      calc
        _ = ((d * (u / d)) ^ 2).gcd ((d * (v / d)) ^ 2) :=
          congrArg₂ Nat.gcd (congrArg (· ^ 2) (eq u hu)) (congrArg (· ^ 2) (eq v hv))
        _ = _ := by
          rw [mul_pow, mul_pow, Nat.gcd_mul_left, (cop.pow 2 2).gcd_eq_one, Nat.mul_one]
    change (max u v) ^ 2 / (u ^ 2).gcd (v ^ 2) = ((max u v) / d) ^ 2; rw [g]; symm;
    apply Nat.div_pow; rcases le_total u v with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]

private theorem oneStep (P : ℤ × ℤ) : K (G P) = (K P) ^ 2 := by
  obtain ⟨x, y⟩ := P
  have eq : lin (G (x, y)) = (35 * (lin (x, y)).1 ^ 2, 35 * (lin (x, y)).2 ^ 2) := by
    apply Prod.ext <;> dsimp [lin, G] <;> ring
  unfold K; rw [eq, homH _ _ _ (by decide)]; exact squareH _ _

private theorem iterateC (n : ℕ) (P : ℤ × ℤ) : K (G^[n] P) = (K P) ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', oneStep, ih, ← pow_mul, pow_succ]

private theorem gcdBound (x y : ℤ) (hc : Int.gcd x y = 1) :
    Int.gcd (6 * x + y) (x + 6 * y) ∣ 35 := by
  let d : ℕ := Int.gcd (6 * x + y) (x + 6 * y);
  obtain ⟨u, hu⟩ := Int.gcd_dvd_left (6 * x + y) (x + 6 * y);
  obtain ⟨v, hv⟩ := Int.gcd_dvd_right (6 * x + y) (x + 6 * y);
  have e := Int.gcd_eq_gcd_ab x y; rw [hc] at e; norm_num only [Nat.cast_one] at e
  have h : (d : ℤ) ∣ 35 := by
    refine ⟨(6 * u - v) * x.gcdA y + (6 * v - u) * x.gcdB y, ?_⟩
    change 6 * x + y = (d : ℤ) * u at hu; change x + 6 * y = (d : ℤ) * v at hv;
    linear_combination
      35 * e + (6 * x.gcdA y - x.gcdB y) * hu + (6 * x.gcdB y - x.gcdA y) * hv
  exact_mod_cast h

private def subP0 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 54325015043379712 else 55340549087844895749)
      else (if x < 3 then 83100420600327311877 else 83046693789001584644))
    else
      (if x < 6 then (if x < 5 then 120084648967277906949 else 166165305119867412490)
      else (if x < 7 then 175370838681413756423 else 120066529499239677960)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 180602071678199296 else 175244737754679485958)
      else (if x < 11 then 120047952082057565705 else 175424670084187825673))
    else
      (if x < 14 then (if x < 13 then 175352683544076363270 else 184954535864352905737)
      else (if x < 15 then 120570933963307097120 else 148258959675184644133))))

private def subP1 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 487024279231669248 else 129127878602279097895)
      else (if x < 3 then 166723260887469401639 else 175694991614820492821))
    else
      (if x < 6 then (if x < 5 then 92936987384573336103 else 175947054518844270631)
      else (if x < 7 then 175623077438196285466 else 703267086895159808)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 175244458410950273055 else 148024315234226022425)
      else (if x < 11 then 120607101710984026151 else 175802939946566425639))
    else
      (if x < 14 then (if x < 13 then 175731163622816098328 else 120606927644683665440)
      else (if x < 15 then 702986436950108160 else 470628916963352064))))

private def subP2 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 387384231056667339816 else 710848167393390007848)
      else (if x < 3 then 710580658410290970651 else 452632523116983640616))
    else
      (if x < 6 then (if x < 5 then 729332453467257609248 else 535444749012202160154)
      else (if x < 7 then 687328231197008896 else 728648152752081630760)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 729078739092876598811 else 480320018531256920608)
      else (if x < 11 then 563330123173077491237 else 729099532645125103131))
    else
      (if x < 14 then (if x < 13 then 480140544904657633317 else 722337847237189120)
      else (if x < 15 then 728648645398390411285 else 397325575116293433384))))

private def subP3 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 627911704044462710309 else 729045489924201020443)
      else (if x < 3 then 489562075185385858086 else 729368341733087641632))
    else
      (if x < 6 then (if x < 5 then 453142215044666368 else 479618126935566084644)
      else (if x < 7 then 729186825556139212327 else 729081516046394891803)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 471114768153411873312 else 581794881724613692453)
      else (if x < 11 then 729117230247662583834 else 543213317999580160))
    else
      (if x < 14 then (if x < 13 then 728648258371769900583 else 655309777266743221781)
      else (if x < 15 then 369657920331228146215 else 729368798500846083624))))

private def subP4 (x : ℕ) : ℕ :=
  (if x < 1 then 729045489931304074776 else (if x < 2 then 471115331179869372454 else 0))

private def sub (n : ℕ) : ℕ :=
  let j := n / 8 % 16;
  let s := n / 128;
  let v :=
    (if s < 2 then (if s < 1 then subP0 j else subP1 j)
    else (if s < 3 then subP2 j else (if s < 4 then subP3 j else subP4 j)));
  (v >>> (9 * (n % 8))) % 512

private def off (i : Fin 4) : ℕ :=
  ![0, 36, 107, 248] i

private def lowN (i : Fin 4) : ℕ :=
  ![5, 10, 20, 40] i

private def lowD (i : Fin 4) : ℕ :=
  ![34, 69, 139, 279] i

private def highN (i : Fin 4) : ℕ :=
  ![244, 489, 979, 1959] i

private def okPt (i : Fin 4) (x y : ℤ) : Bool :=
  if normed x y then
    let h := size x y;
    let k := K (x, y);
    decide
      (0 < h ∧
        lowN i * h ≤ k * lowD i ∧
          (lowN i * h = k * lowD i ↔
              ((x = 1 - (B i : ℤ) ∧ y = (B i : ℤ) - 6) ∨
                (x = 6 - (B i : ℤ) ∧ y = (B i : ℤ) - 1))) ∧
            k * (B i) ≤ highN i * h ∧
              (k * (B i) = highN i * h ↔
                  ((x = (B i : ℤ) ∧ y = (B i : ℤ) - 1) ∨
                    (y = (B i : ℤ) ∧ x = (B i : ℤ) - 1))) ∧
                (k = h ↔ y = 1 ∧ (x = 1 ∨ x = -1)))
  else true

private def rowOK (i : Fin 4) (y : ℕ) : Prop :=
  (List.range (2 * B i + 1)).all (fun a ↦ okPt i ((a : ℤ) - (B i : ℤ)) y) = true ∧
    rowD i y = sub (off i + y)

private def r0 (y : ℕ) : Prop :=
  rowOK 0 y

private theorem ck0C0 : ∀ t : Fin 2, r0 (0 + t.val) := by unfold r0 rowOK; decide +kernel

private theorem ck0C1 : ∀ t : Fin 2, r0 (2 + t.val) := by unfold r0 rowOK; decide +kernel

private theorem ck0C2 : ∀ t : Fin 2, r0 (4 + t.val) := by unfold r0 rowOK; decide +kernel

private theorem ck0C3 : ∀ t : Fin 2, r0 (6 + t.val) := by unfold r0 rowOK; decide +kernel

private theorem ck0C4 : ∀ t : Fin 2, r0 (8 + t.val) := by unfold r0 rowOK; decide +kernel

private theorem ck0C5 : ∀ t : Fin 2, r0 (10 + t.val) := by unfold r0 rowOK; decide +kernel

private theorem ck0C6 : ∀ t : Fin 2, r0 (12 + t.val) := by unfold r0 rowOK; decide +kernel

private theorem ck0C7 : ∀ t : Fin 2, r0 (14 + t.val) := by unfold r0 rowOK; decide +kernel

private theorem ck0C8 : ∀ t : Fin 2, r0 (16 + t.val) := by unfold r0 rowOK; decide +kernel

private theorem ck0C9 : ∀ t : Fin 2, r0 (18 + t.val) := by unfold r0 rowOK; decide +kernel

private theorem ck0C10 : ∀ t : Fin 2, r0 (20 + t.val) := by unfold r0 rowOK; decide +kernel

private theorem ck0C11 : ∀ t : Fin 2, r0 (22 + t.val) := by unfold r0 rowOK; decide +kernel

private theorem ck0C12 : ∀ t : Fin 2, r0 (24 + t.val) := by unfold r0 rowOK; decide +kernel

private theorem ck0C13 : ∀ t : Fin 2, r0 (26 + t.val) := by unfold r0 rowOK; decide +kernel

private theorem ck0C14 : ∀ t : Fin 2, r0 (28 + t.val) := by unfold r0 rowOK; decide +kernel

private theorem ck0C15 : ∀ t : Fin 2, r0 (30 + t.val) := by unfold r0 rowOK; decide +kernel

private theorem ck0C16 : ∀ t : Fin 2, r0 (32 + t.val) := by unfold r0 rowOK; decide +kernel

private theorem ck0C17 : ∀ t : Fin 2, r0 (34 + t.val) := by unfold r0 rowOK; decide +kernel

private theorem ck0 (n : ℕ) (hn : n ≤ 35) : r0 n := by
  let b : Fin 18 := ⟨n / 2, by omega⟩; let t : Fin 2 := Fin.ofNat 2 n;
  have h : ∀ b : Fin 18, r0 (2 * b.val + t.val) := by
    intro b; fin_cases b
    · exact ck0C0 t
    · exact ck0C1 t
    · exact ck0C2 t
    · exact ck0C3 t
    · exact ck0C4 t
    · exact ck0C5 t
    · exact ck0C6 t
    · exact ck0C7 t
    · exact ck0C8 t
    · exact ck0C9 t
    · exact ck0C10 t
    · exact ck0C11 t
    · exact ck0C12 t
    · exact ck0C13 t
    · exact ck0C14 t
    · exact ck0C15 t
    · exact ck0C16 t
    · exact ck0C17 t
  have e : 2 * b.val + t.val = n := by change 2 * (n / 2) + n % 2 = n; omega
  exact e ▸ h b

private def r1 (y : ℕ) : Prop :=
  rowOK 1 y

private theorem ck1C0 : ∀ t : Fin 2, r1 (0 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C1 : ∀ t : Fin 2, r1 (2 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C2 : ∀ t : Fin 2, r1 (4 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C3 : ∀ t : Fin 2, r1 (6 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C4 : ∀ t : Fin 2, r1 (8 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C5 : ∀ t : Fin 2, r1 (10 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C6 : ∀ t : Fin 2, r1 (12 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C7 : ∀ t : Fin 2, r1 (14 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C8 : ∀ t : Fin 2, r1 (16 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C9 : ∀ t : Fin 2, r1 (18 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C10 : ∀ t : Fin 2, r1 (20 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C11 : ∀ t : Fin 2, r1 (22 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C12 : ∀ t : Fin 2, r1 (24 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C13 : ∀ t : Fin 2, r1 (26 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C14 : ∀ t : Fin 2, r1 (28 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C15 : ∀ t : Fin 2, r1 (30 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C16 : ∀ t : Fin 2, r1 (32 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C17 : ∀ t : Fin 2, r1 (34 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C18 : ∀ t : Fin 2, r1 (36 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C19 : ∀ t : Fin 2, r1 (38 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C20 : ∀ t : Fin 2, r1 (40 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C21 : ∀ t : Fin 2, r1 (42 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C22 : ∀ t : Fin 2, r1 (44 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C23 : ∀ t : Fin 2, r1 (46 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C24 : ∀ t : Fin 2, r1 (48 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C25 : ∀ t : Fin 2, r1 (50 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C26 : ∀ t : Fin 2, r1 (52 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C27 : ∀ t : Fin 2, r1 (54 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C28 : ∀ t : Fin 2, r1 (56 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C29 : ∀ t : Fin 2, r1 (58 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C30 : ∀ t : Fin 2, r1 (60 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C31 : ∀ t : Fin 2, r1 (62 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C32 : ∀ t : Fin 2, r1 (64 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C33 : ∀ t : Fin 2, r1 (66 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C34 : ∀ t : Fin 2, r1 (68 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1C35 : ∀ t : Fin 1, r1 (70 + t.val) := by unfold r1 rowOK; decide +kernel

private theorem ck1 (n : ℕ) (hn : n ≤ 70) : r1 n := by
  by_cases high : 70 ≤ n
  · let t : Fin 1 := ⟨n - 70, by omega⟩; have e : 70 + t.val = n := by dsimp [t]; omega
    exact e ▸ ck1C35 t
  let b : Fin 35 := ⟨n / 2, by omega⟩; let t : Fin 2 := Fin.ofNat 2 n;
  have h : ∀ b : Fin 35, r1 (2 * b.val + t.val) := by
    intro b; fin_cases b
    · exact ck1C0 t
    · exact ck1C1 t
    · exact ck1C2 t
    · exact ck1C3 t
    · exact ck1C4 t
    · exact ck1C5 t
    · exact ck1C6 t
    · exact ck1C7 t
    · exact ck1C8 t
    · exact ck1C9 t
    · exact ck1C10 t
    · exact ck1C11 t
    · exact ck1C12 t
    · exact ck1C13 t
    · exact ck1C14 t
    · exact ck1C15 t
    · exact ck1C16 t
    · exact ck1C17 t
    · exact ck1C18 t
    · exact ck1C19 t
    · exact ck1C20 t
    · exact ck1C21 t
    · exact ck1C22 t
    · exact ck1C23 t
    · exact ck1C24 t
    · exact ck1C25 t
    · exact ck1C26 t
    · exact ck1C27 t
    · exact ck1C28 t
    · exact ck1C29 t
    · exact ck1C30 t
    · exact ck1C31 t
    · exact ck1C32 t
    · exact ck1C33 t
    · exact ck1C34 t
  have e : 2 * b.val + t.val = n := by change 2 * (n / 2) + n % 2 = n; omega
  exact e ▸ h b

private def r2 (y : ℕ) : Prop :=
  rowOK 2 y

private theorem ck2C0 : ∀ t : Fin 2, r2 (0 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C1 : ∀ t : Fin 2, r2 (2 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C2 : ∀ t : Fin 2, r2 (4 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C3 : ∀ t : Fin 2, r2 (6 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C4 : ∀ t : Fin 2, r2 (8 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C5 : ∀ t : Fin 2, r2 (10 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C6 : ∀ t : Fin 2, r2 (12 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C7 : ∀ t : Fin 2, r2 (14 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C8 : ∀ t : Fin 2, r2 (16 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C9 : ∀ t : Fin 2, r2 (18 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C10 : ∀ t : Fin 2, r2 (20 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C11 : ∀ t : Fin 2, r2 (22 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C12 : ∀ t : Fin 2, r2 (24 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C13 : ∀ t : Fin 2, r2 (26 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C14 : ∀ t : Fin 2, r2 (28 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C15 : ∀ t : Fin 2, r2 (30 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C16 : ∀ t : Fin 2, r2 (32 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C17 : ∀ t : Fin 2, r2 (34 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C18 : ∀ t : Fin 2, r2 (36 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C19 : ∀ t : Fin 2, r2 (38 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C20 : ∀ t : Fin 2, r2 (40 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C21 : ∀ t : Fin 2, r2 (42 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C22 : ∀ t : Fin 2, r2 (44 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C23 : ∀ t : Fin 2, r2 (46 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C24 : ∀ t : Fin 2, r2 (48 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C25 : ∀ t : Fin 2, r2 (50 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C26 : ∀ t : Fin 2, r2 (52 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C27 : ∀ t : Fin 2, r2 (54 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C28 : ∀ t : Fin 2, r2 (56 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C29 : ∀ t : Fin 2, r2 (58 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C30 : ∀ t : Fin 2, r2 (60 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C31 : ∀ t : Fin 2, r2 (62 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C32 : ∀ t : Fin 2, r2 (64 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C33 : ∀ t : Fin 2, r2 (66 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C34 : ∀ t : Fin 2, r2 (68 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C35 : ∀ t : Fin 2, r2 (70 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C36 : ∀ t : Fin 2, r2 (72 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C37 : ∀ t : Fin 2, r2 (74 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C38 : ∀ t : Fin 2, r2 (76 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C39 : ∀ t : Fin 2, r2 (78 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C40 : ∀ t : Fin 2, r2 (80 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C41 : ∀ t : Fin 2, r2 (82 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C42 : ∀ t : Fin 2, r2 (84 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C43 : ∀ t : Fin 2, r2 (86 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C44 : ∀ t : Fin 2, r2 (88 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C45 : ∀ t : Fin 2, r2 (90 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C46 : ∀ t : Fin 2, r2 (92 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C47 : ∀ t : Fin 2, r2 (94 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C48 : ∀ t : Fin 2, r2 (96 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C49 : ∀ t : Fin 2, r2 (98 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C50 : ∀ t : Fin 2, r2 (100 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C51 : ∀ t : Fin 2, r2 (102 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C52 : ∀ t : Fin 2, r2 (104 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C53 : ∀ t : Fin 2, r2 (106 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C54 : ∀ t : Fin 2, r2 (108 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C55 : ∀ t : Fin 2, r2 (110 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C56 : ∀ t : Fin 2, r2 (112 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C57 : ∀ t : Fin 2, r2 (114 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C58 : ∀ t : Fin 2, r2 (116 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C59 : ∀ t : Fin 2, r2 (118 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C60 : ∀ t : Fin 2, r2 (120 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C61 : ∀ t : Fin 2, r2 (122 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C62 : ∀ t : Fin 2, r2 (124 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C63 : ∀ t : Fin 2, r2 (126 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C64 : ∀ t : Fin 2, r2 (128 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C65 : ∀ t : Fin 2, r2 (130 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C66 : ∀ t : Fin 2, r2 (132 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C67 : ∀ t : Fin 2, r2 (134 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C68 : ∀ t : Fin 2, r2 (136 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C69 : ∀ t : Fin 2, r2 (138 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2C70 : ∀ t : Fin 1, r2 (140 + t.val) := by unfold r2 rowOK; decide +kernel

private theorem ck2 (n : ℕ) (hn : n ≤ 140) : r2 n := by
  by_cases high : 140 ≤ n
  · let t : Fin 1 := ⟨n - 140, by omega⟩; have e : 140 + t.val = n := by dsimp [t]; omega
    exact e ▸ ck2C70 t
  let b : Fin 70 := ⟨n / 2, by omega⟩; let t : Fin 2 := Fin.ofNat 2 n;
  have h : ∀ b : Fin 70, r2 (2 * b.val + t.val) := by
    intro b; fin_cases b
    · exact ck2C0 t
    · exact ck2C1 t
    · exact ck2C2 t
    · exact ck2C3 t
    · exact ck2C4 t
    · exact ck2C5 t
    · exact ck2C6 t
    · exact ck2C7 t
    · exact ck2C8 t
    · exact ck2C9 t
    · exact ck2C10 t
    · exact ck2C11 t
    · exact ck2C12 t
    · exact ck2C13 t
    · exact ck2C14 t
    · exact ck2C15 t
    · exact ck2C16 t
    · exact ck2C17 t
    · exact ck2C18 t
    · exact ck2C19 t
    · exact ck2C20 t
    · exact ck2C21 t
    · exact ck2C22 t
    · exact ck2C23 t
    · exact ck2C24 t
    · exact ck2C25 t
    · exact ck2C26 t
    · exact ck2C27 t
    · exact ck2C28 t
    · exact ck2C29 t
    · exact ck2C30 t
    · exact ck2C31 t
    · exact ck2C32 t
    · exact ck2C33 t
    · exact ck2C34 t
    · exact ck2C35 t
    · exact ck2C36 t
    · exact ck2C37 t
    · exact ck2C38 t
    · exact ck2C39 t
    · exact ck2C40 t
    · exact ck2C41 t
    · exact ck2C42 t
    · exact ck2C43 t
    · exact ck2C44 t
    · exact ck2C45 t
    · exact ck2C46 t
    · exact ck2C47 t
    · exact ck2C48 t
    · exact ck2C49 t
    · exact ck2C50 t
    · exact ck2C51 t
    · exact ck2C52 t
    · exact ck2C53 t
    · exact ck2C54 t
    · exact ck2C55 t
    · exact ck2C56 t
    · exact ck2C57 t
    · exact ck2C58 t
    · exact ck2C59 t
    · exact ck2C60 t
    · exact ck2C61 t
    · exact ck2C62 t
    · exact ck2C63 t
    · exact ck2C64 t
    · exact ck2C65 t
    · exact ck2C66 t
    · exact ck2C67 t
    · exact ck2C68 t
    · exact ck2C69 t
  have e : 2 * b.val + t.val = n := by change 2 * (n / 2) + n % 2 = n; omega
  exact e ▸ h b

private def r3 (y : ℕ) : Prop :=
  rowOK 3 y

private theorem ck3C0 : ∀ t : Fin 2, r3 (0 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C1 : ∀ t : Fin 2, r3 (2 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C2 : ∀ t : Fin 2, r3 (4 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C3 : ∀ t : Fin 2, r3 (6 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C4 : ∀ t : Fin 2, r3 (8 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C5 : ∀ t : Fin 2, r3 (10 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C6 : ∀ t : Fin 2, r3 (12 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C7 : ∀ t : Fin 2, r3 (14 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C8 : ∀ t : Fin 2, r3 (16 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C9 : ∀ t : Fin 2, r3 (18 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C10 : ∀ t : Fin 2, r3 (20 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C11 : ∀ t : Fin 2, r3 (22 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C12 : ∀ t : Fin 2, r3 (24 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C13 : ∀ t : Fin 2, r3 (26 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C14 : ∀ t : Fin 2, r3 (28 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C15 : ∀ t : Fin 2, r3 (30 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C16 : ∀ t : Fin 2, r3 (32 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C17 : ∀ t : Fin 2, r3 (34 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C18 : ∀ t : Fin 2, r3 (36 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C19 : ∀ t : Fin 2, r3 (38 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C20 : ∀ t : Fin 2, r3 (40 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C21 : ∀ t : Fin 2, r3 (42 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C22 : ∀ t : Fin 2, r3 (44 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C23 : ∀ t : Fin 2, r3 (46 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C24 : ∀ t : Fin 2, r3 (48 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C25 : ∀ t : Fin 2, r3 (50 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C26 : ∀ t : Fin 2, r3 (52 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C27 : ∀ t : Fin 2, r3 (54 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C28 : ∀ t : Fin 2, r3 (56 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C29 : ∀ t : Fin 2, r3 (58 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C30 : ∀ t : Fin 2, r3 (60 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C31 : ∀ t : Fin 2, r3 (62 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C32 : ∀ t : Fin 2, r3 (64 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C33 : ∀ t : Fin 2, r3 (66 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C34 : ∀ t : Fin 2, r3 (68 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C35 : ∀ t : Fin 2, r3 (70 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C36 : ∀ t : Fin 2, r3 (72 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C37 : ∀ t : Fin 2, r3 (74 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C38 : ∀ t : Fin 2, r3 (76 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C39 : ∀ t : Fin 2, r3 (78 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C40 : ∀ t : Fin 2, r3 (80 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C41 : ∀ t : Fin 2, r3 (82 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C42 : ∀ t : Fin 2, r3 (84 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C43 : ∀ t : Fin 2, r3 (86 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C44 : ∀ t : Fin 2, r3 (88 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C45 : ∀ t : Fin 2, r3 (90 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C46 : ∀ t : Fin 2, r3 (92 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C47 : ∀ t : Fin 2, r3 (94 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C48 : ∀ t : Fin 2, r3 (96 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C49 : ∀ t : Fin 2, r3 (98 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C50 : ∀ t : Fin 2, r3 (100 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C51 : ∀ t : Fin 2, r3 (102 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C52 : ∀ t : Fin 2, r3 (104 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C53 : ∀ t : Fin 2, r3 (106 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C54 : ∀ t : Fin 2, r3 (108 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C55 : ∀ t : Fin 2, r3 (110 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C56 : ∀ t : Fin 2, r3 (112 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C57 : ∀ t : Fin 2, r3 (114 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C58 : ∀ t : Fin 2, r3 (116 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C59 : ∀ t : Fin 2, r3 (118 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C60 : ∀ t : Fin 2, r3 (120 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C61 : ∀ t : Fin 2, r3 (122 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C62 : ∀ t : Fin 2, r3 (124 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C63 : ∀ t : Fin 2, r3 (126 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C64 : ∀ t : Fin 2, r3 (128 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C65 : ∀ t : Fin 2, r3 (130 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C66 : ∀ t : Fin 2, r3 (132 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C67 : ∀ t : Fin 2, r3 (134 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C68 : ∀ t : Fin 2, r3 (136 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C69 : ∀ t : Fin 2, r3 (138 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C70 : ∀ t : Fin 2, r3 (140 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C71 : ∀ t : Fin 2, r3 (142 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C72 : ∀ t : Fin 2, r3 (144 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C73 : ∀ t : Fin 2, r3 (146 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C74 : ∀ t : Fin 2, r3 (148 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C75 : ∀ t : Fin 2, r3 (150 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C76 : ∀ t : Fin 2, r3 (152 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C77 : ∀ t : Fin 2, r3 (154 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C78 : ∀ t : Fin 2, r3 (156 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C79 : ∀ t : Fin 2, r3 (158 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C80 : ∀ t : Fin 2, r3 (160 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C81 : ∀ t : Fin 2, r3 (162 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C82 : ∀ t : Fin 2, r3 (164 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C83 : ∀ t : Fin 2, r3 (166 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C84 : ∀ t : Fin 2, r3 (168 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C85 : ∀ t : Fin 2, r3 (170 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C86 : ∀ t : Fin 2, r3 (172 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C87 : ∀ t : Fin 2, r3 (174 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C88 : ∀ t : Fin 2, r3 (176 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C89 : ∀ t : Fin 2, r3 (178 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C90 : ∀ t : Fin 2, r3 (180 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C91 : ∀ t : Fin 2, r3 (182 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C92 : ∀ t : Fin 2, r3 (184 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C93 : ∀ t : Fin 2, r3 (186 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C94 : ∀ t : Fin 2, r3 (188 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C95 : ∀ t : Fin 2, r3 (190 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C96 : ∀ t : Fin 2, r3 (192 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C97 : ∀ t : Fin 2, r3 (194 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C98 : ∀ t : Fin 2, r3 (196 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C99 : ∀ t : Fin 2, r3 (198 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C100 : ∀ t : Fin 2, r3 (200 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C101 : ∀ t : Fin 2, r3 (202 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C102 : ∀ t : Fin 2, r3 (204 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C103 : ∀ t : Fin 2, r3 (206 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C104 : ∀ t : Fin 2, r3 (208 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C105 : ∀ t : Fin 2, r3 (210 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C106 : ∀ t : Fin 2, r3 (212 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C107 : ∀ t : Fin 2, r3 (214 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C108 : ∀ t : Fin 2, r3 (216 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C109 : ∀ t : Fin 2, r3 (218 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C110 : ∀ t : Fin 2, r3 (220 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C111 : ∀ t : Fin 2, r3 (222 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C112 : ∀ t : Fin 2, r3 (224 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C113 : ∀ t : Fin 2, r3 (226 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C114 : ∀ t : Fin 2, r3 (228 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C115 : ∀ t : Fin 2, r3 (230 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C116 : ∀ t : Fin 2, r3 (232 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C117 : ∀ t : Fin 2, r3 (234 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C118 : ∀ t : Fin 2, r3 (236 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C119 : ∀ t : Fin 2, r3 (238 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C120 : ∀ t : Fin 2, r3 (240 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C121 : ∀ t : Fin 2, r3 (242 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C122 : ∀ t : Fin 2, r3 (244 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C123 : ∀ t : Fin 2, r3 (246 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C124 : ∀ t : Fin 2, r3 (248 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C125 : ∀ t : Fin 2, r3 (250 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C126 : ∀ t : Fin 2, r3 (252 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C127 : ∀ t : Fin 2, r3 (254 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C128 : ∀ t : Fin 2, r3 (256 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C129 : ∀ t : Fin 2, r3 (258 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C130 : ∀ t : Fin 2, r3 (260 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C131 : ∀ t : Fin 2, r3 (262 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C132 : ∀ t : Fin 2, r3 (264 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C133 : ∀ t : Fin 2, r3 (266 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C134 : ∀ t : Fin 2, r3 (268 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C135 : ∀ t : Fin 2, r3 (270 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C136 : ∀ t : Fin 2, r3 (272 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C137 : ∀ t : Fin 2, r3 (274 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C138 : ∀ t : Fin 2, r3 (276 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C139 : ∀ t : Fin 2, r3 (278 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3C140 : ∀ t : Fin 1, r3 (280 + t.val) := by unfold r3 rowOK; decide +kernel

private theorem ck3 (n : ℕ) (hn : n ≤ 280) : r3 n := by
  by_cases high : 280 ≤ n
  · let t : Fin 1 := ⟨n - 280, by omega⟩; have e : 280 + t.val = n := by dsimp [t]; omega
    exact e ▸ ck3C140 t
  let b : Fin 140 := ⟨n / 2, by omega⟩; let t : Fin 2 := Fin.ofNat 2 n;
  have h : ∀ b : Fin 140, r3 (2 * b.val + t.val) := by
    intro b; fin_cases b
    · exact ck3C0 t
    · exact ck3C1 t
    · exact ck3C2 t
    · exact ck3C3 t
    · exact ck3C4 t
    · exact ck3C5 t
    · exact ck3C6 t
    · exact ck3C7 t
    · exact ck3C8 t
    · exact ck3C9 t
    · exact ck3C10 t
    · exact ck3C11 t
    · exact ck3C12 t
    · exact ck3C13 t
    · exact ck3C14 t
    · exact ck3C15 t
    · exact ck3C16 t
    · exact ck3C17 t
    · exact ck3C18 t
    · exact ck3C19 t
    · exact ck3C20 t
    · exact ck3C21 t
    · exact ck3C22 t
    · exact ck3C23 t
    · exact ck3C24 t
    · exact ck3C25 t
    · exact ck3C26 t
    · exact ck3C27 t
    · exact ck3C28 t
    · exact ck3C29 t
    · exact ck3C30 t
    · exact ck3C31 t
    · exact ck3C32 t
    · exact ck3C33 t
    · exact ck3C34 t
    · exact ck3C35 t
    · exact ck3C36 t
    · exact ck3C37 t
    · exact ck3C38 t
    · exact ck3C39 t
    · exact ck3C40 t
    · exact ck3C41 t
    · exact ck3C42 t
    · exact ck3C43 t
    · exact ck3C44 t
    · exact ck3C45 t
    · exact ck3C46 t
    · exact ck3C47 t
    · exact ck3C48 t
    · exact ck3C49 t
    · exact ck3C50 t
    · exact ck3C51 t
    · exact ck3C52 t
    · exact ck3C53 t
    · exact ck3C54 t
    · exact ck3C55 t
    · exact ck3C56 t
    · exact ck3C57 t
    · exact ck3C58 t
    · exact ck3C59 t
    · exact ck3C60 t
    · exact ck3C61 t
    · exact ck3C62 t
    · exact ck3C63 t
    · exact ck3C64 t
    · exact ck3C65 t
    · exact ck3C66 t
    · exact ck3C67 t
    · exact ck3C68 t
    · exact ck3C69 t
    · exact ck3C70 t
    · exact ck3C71 t
    · exact ck3C72 t
    · exact ck3C73 t
    · exact ck3C74 t
    · exact ck3C75 t
    · exact ck3C76 t
    · exact ck3C77 t
    · exact ck3C78 t
    · exact ck3C79 t
    · exact ck3C80 t
    · exact ck3C81 t
    · exact ck3C82 t
    · exact ck3C83 t
    · exact ck3C84 t
    · exact ck3C85 t
    · exact ck3C86 t
    · exact ck3C87 t
    · exact ck3C88 t
    · exact ck3C89 t
    · exact ck3C90 t
    · exact ck3C91 t
    · exact ck3C92 t
    · exact ck3C93 t
    · exact ck3C94 t
    · exact ck3C95 t
    · exact ck3C96 t
    · exact ck3C97 t
    · exact ck3C98 t
    · exact ck3C99 t
    · exact ck3C100 t
    · exact ck3C101 t
    · exact ck3C102 t
    · exact ck3C103 t
    · exact ck3C104 t
    · exact ck3C105 t
    · exact ck3C106 t
    · exact ck3C107 t
    · exact ck3C108 t
    · exact ck3C109 t
    · exact ck3C110 t
    · exact ck3C111 t
    · exact ck3C112 t
    · exact ck3C113 t
    · exact ck3C114 t
    · exact ck3C115 t
    · exact ck3C116 t
    · exact ck3C117 t
    · exact ck3C118 t
    · exact ck3C119 t
    · exact ck3C120 t
    · exact ck3C121 t
    · exact ck3C122 t
    · exact ck3C123 t
    · exact ck3C124 t
    · exact ck3C125 t
    · exact ck3C126 t
    · exact ck3C127 t
    · exact ck3C128 t
    · exact ck3C129 t
    · exact ck3C130 t
    · exact ck3C131 t
    · exact ck3C132 t
    · exact ck3C133 t
    · exact ck3C134 t
    · exact ck3C135 t
    · exact ck3C136 t
    · exact ck3C137 t
    · exact ck3C138 t
    · exact ck3C139 t
  have e : 2 * b.val + t.val = n := by change 2 * (n / 2) + n % 2 = n; omega
  exact e ▸ h b

private theorem rowV (i : Fin 4) (y : ℕ) (hy : y ≤ B i) : rowOK i y := by
  fin_cases i
  · exact ck0 y hy
  · exact ck1 y hy
  · exact ck2 y hy
  · exact ck3 y hy

private theorem actualPt (i : Fin 4) (x y : ℤ) (hx : normed x y = true)
    (bound : size x y ≤ B i) :
    lo i ≤ slope x y ∧
      (lo i = slope x y ↔ minPt i x y) ∧
        slope x y ≤ hi i ∧
          (slope x y = hi i ↔ maxPt i x y) ∧ (slope x y = 1 ↔ y = 1 ∧ (x = 1 ∨ x = -1)) := by
  have nn := of_decide_eq_true hx; change Int.gcd x y = 1 ∧ (0 < y ∨ x = 1 ∧ y = 0) at nn
  have b1 : x.natAbs ≤ B i := le_trans (le_max_left _ _) bound;
  have b2 : y.natAbs ≤ B i := le_trans (le_max_right _ _) bound
  have xx : -(B i : ℤ) ≤ x ∧ x ≤ (B i : ℤ) := by
    rw [← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast b1
  have yy : 0 ≤ y := by omega
  have ht := rowV i y.toNat (by
  omega); let a : ℕ := (x + (B i : ℤ)).toNat
  have ha : a < 2 * B i + 1 := by dsimp [a]; omega
  have e : (a : ℤ) - (B i : ℤ) = x := by dsimp [a]; omega
  have h := List.all_eq_true.mp ht.1 a (List.mem_range.mpr ha); rw [e] at h;
  change okPt i x (y.toNat : ℤ) = true at h; rw [Int.toNat_of_nonneg yy] at h;
  unfold okPt at h; rw [ite_eq_left hx] at h; have z := of_decide_eq_true h
  have hs : 0 < (size x y : ℚ) := by exact_mod_cast z.1
  have ld : 0 < (lowD i : ℚ) := by fin_cases i <;> decide
  have hd : 0 < (B i : ℚ) := by fin_cases i <;> decide
  change (lowN i : ℚ) / lowD i ≤ (K (x, y) : ℚ) / size x y ∧ _
  refine ⟨(div_le_div_iff₀ ld hs).mpr (by exact_mod_cast z.2.1), ?_, ?_, ?_, ?_⟩
  · change ((lowN i : ℚ) / lowD i = (K (x, y) : ℚ) / size x y) ↔ _;
    rw [div_eq_div_iff ld.ne' hs.ne']; unfold minPt; exact_mod_cast z.2.2.1
  · change (K (x, y) : ℚ) / size x y ≤ (highN i : ℚ) / B i; rw [div_le_div_iff₀ hs hd];
    exact_mod_cast z.2.2.2.1
  · change ((K (x, y) : ℚ) / size x y = (highN i : ℚ) / B i) ↔ _;
    rw [div_eq_div_iff hs.ne' hd.ne']; unfold maxPt; exact_mod_cast z.2.2.2.2.1
  · unfold slope; rw [div_eq_one_iff_eq hs.ne']; exact_mod_cast z.2.2.2.2.2

private theorem dropC (i : Fin 4) : drops i = ![184, 740, 2980, 11918] i := by
  have eq :
    (List.range (B i + 1)).map (rowD i) =
      (List.range (B i + 1)).map (fun y ↦ sub (off i + y)) := by
    apply List.map_congr_left; intro y hy
    exact (rowV i y (by have h := List.mem_range.mp hy; omega)).2
  unfold drops; rw [eq]; fin_cases i <;> decide +kernel

/-- **Find sharp height distortion for conjugated squaring**

Let $M[x:y]=[6x+y:x+6y]$, $G=M^{-1}\circ(z\mapsto z^2)\circ M$, and $K(P)=H(MP)$ for the
primitive-coordinate height $H([x:y])=\max(|x|,|y|)$. The common factor of the two image
coordinates divides $35$ if $x,y$ are coprime. The renormalized height obeys
$K(G^nP)=K(P)^{2^n}$ at every finite iteration.

For $H(P)\le B$ with $B=35,70,140,280$ the sharp maxima of $K/H$ are
$244/35,489/70,979/140,1959/280$, exactly at $[B:B-1],[B-1:B]$. The minima are
$5/34,10/69,20/139,40/279$, exactly at $[1-B:B-6],[6-B:B-1]$. In the four boxes
$184,740,2980,11918$ points have $K < H$, respectively. Only $[1:1]$ and $[-1:1]$ have equal
heights. Infinity is included. These are finite-box extrema.

Source: Joseph H. Silverman, [*The Arithmetic of Dynamical Systems*](https://www.math.brown.edu/johsilve/Presentations/KuwaitLecture2007.pdf#page=29)
Kuwait Lecture, Cambridge, 20 February 2007, printed slides 17 and 22 (PDF pp. 23 and 29), on
the change in ordinary height under a morphism and the ordinary height being canonical for a
power map; the lecture attributes the joint height result to Kawaguchi and Silverman. The
conjugation, four bounded comparisons and equality cases are derived here. -/
public theorem sharp_height_distortion_for_conjugated_squaring :
    let size (u v : ℤ) : ℕ := max u.natAbs v.natAbs
    let ht (u v : ℤ) : ℕ := size u v / Int.gcd u v
    let lin (P : ℤ × ℤ) : ℤ × ℤ := (6 * P.1 + P.2, P.1 + 6 * P.2)
    let K (P : ℤ × ℤ) : ℕ := ht (lin P).1 (lin P).2
    let G (P : ℤ × ℤ) : ℤ × ℤ :=
      let (a, b) := lin P;
      (6 * a ^ 2 - b ^ 2, 6 * b ^ 2 - a ^ 2)
    let B (i : Fin 4) : ℕ := ![35, 70, 140, 280] i
    let normed (x y : ℤ) : Bool := decide (Int.gcd x y = 1 ∧ (0 < y ∨ x = 1 ∧ y = 0))
    let slope (x y : ℤ) : ℚ := (K (x, y) : ℚ) / (size x y : ℚ)
    let lo (i : Fin 4) : ℚ :=
      (((![5, 10, 20, 40] i : ℕ) : ℚ)) / (((![34, 69, 139, 279] i : ℕ) : ℚ))
    let hi (i : Fin 4) : ℚ := (((![244, 489, 979, 1959] i : ℕ) : ℚ)) / (B i : ℚ)
    let minPt (i : Fin 4) (x y : ℤ) : Prop :=
      (x = 1 - (B i : ℤ) ∧ y = (B i : ℤ) - 6) ∨ (x = 6 - (B i : ℤ) ∧ y = (B i : ℤ) - 1)
    let maxPt (i : Fin 4) (x y : ℤ) : Prop :=
      (x = (B i : ℤ) ∧ y = (B i : ℤ) - 1) ∨ (y = (B i : ℤ) ∧ x = (B i : ℤ) - 1)
    let rowD (i : Fin 4) (y : ℕ) : ℕ :=
      ((List.range (2 * B i + 1)).filter
          (fun a ↦
            let x : ℤ := (a : ℤ) - (B i : ℤ);
            normed x y && decide (K (x, y) < size x y))).length
    let drops (i : Fin 4) : ℕ := ((List.range (B i + 1)).map (rowD i)).sum
    (∀ n : ℕ, ∀ P : ℤ × ℤ, K (G^[n] P) = (K P) ^ (2 ^ n)) ∧
      (∀ x y : ℤ, Int.gcd x y = 1 → Int.gcd (6 * x + y) (x + 6 * y) ∣ 35) ∧
        (∀ i : Fin 4,
            ∀ x y : ℤ,
              normed x y = true →
                size x y ≤ B i →
                  lo i ≤ slope x y ∧
                    (lo i = slope x y ↔ minPt i x y) ∧
                      slope x y ≤ hi i ∧
                        (slope x y = hi i ↔ maxPt i x y) ∧
                          (slope x y = 1 ↔ y = 1 ∧ (x = 1 ∨ x = -1))) ∧
          ∀ i : Fin 4, drops i = ![184, 740, 2980, 11918] i := by
  intro size ht lin K G B normed slope lo hi minPt maxPt rowD drops
  exact ⟨iterateC, gcdBound, actualPt, dropC⟩

end MetaMathlibExt
