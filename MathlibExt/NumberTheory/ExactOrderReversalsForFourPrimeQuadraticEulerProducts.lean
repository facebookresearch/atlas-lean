/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Classify exact order reversals for four-prime quadratic Euler products -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def pr (i : Fin 4) : ℕ :=
  ![2, 3, 5, 7] i

private def digit (x : Fin 81) (i : Fin 4) : ℕ :=
  x.val / (3 ^ (3 - i.val)) % 3

private def den (s : ℕ) (x : Fin 81) : ℕ :=
  ∏ i : Fin 4, (pr i ^ s + 1 - digit x i)

private def wt (x : Fin 81) : ℕ :=
  ∏ i : Fin 4, if digit x i = 1 then 2 else pr i

private def cmpC (a b : ℕ) : ℕ :=
  if a < b then 0 else if a = b then 1 else 2

private def kind (x y : Fin 81) : ℕ :=
  3 * cmpC (den 1 y) (den 1 x) + cmpC (den 2 y) (den 2 x)

private def subtotal (x : Fin 81) (i : Fin 10) : ℕ :=
  ((List.finRange 81).map
      (fun y ↦
        if i.val = 9 then (if kind x y = 6 then wt x * wt y else 0)
        else (if kind x y = i.val then 1 else 0))).sum

private def total (i : Fin 10) : ℕ :=
  ((List.finRange 81).map (fun x ↦ subtotal x i)).sum

private def bankG0 : Array ℕ :=
  #[80, 0, 0, 0, 1, 0, 0, 0, 0, 0]

private def bankG1 : Array ℕ :=
  #[79, 0, 0, 0, 1, 0, 0, 0, 1, 0]

private def bankG2 : Array ℕ :=
  #[76, 0, 0, 1, 1, 0, 0, 0, 3, 0]

private def bankG3 : Array ℕ :=
  #[78, 0, 0, 0, 1, 0, 0, 0, 2, 0]

private def bankG4 : Array ℕ :=
  #[75, 0, 0, 0, 1, 0, 1, 0, 4, 3360]

private def bankG5 : Array ℕ :=
  #[70, 0, 0, 1, 1, 0, 3, 1, 5, 32760]

private def bankG6 : Array ℕ :=
  #[72, 1, 0, 1, 1, 0, 1, 0, 5, 29400]

private def bankG7 : Array ℕ :=
  #[68, 0, 0, 1, 1, 0, 4, 0, 7, 26760]

private def bankG8 : Array ℕ :=
  #[60, 0, 0, 4, 1, 0, 7, 0, 9, 127260]

private def bankG9 : Array ℕ :=
  #[72, 0, 4, 0, 1, 1, 0, 0, 3, 0]

private def bankG10 : Array ℕ :=
  #[69, 0, 3, 0, 1, 0, 1, 0, 7, 8400]

private def bankG11 : Array ℕ :=
  #[66, 0, 1, 0, 1, 0, 2, 0, 11, 37800]

private def bankG12 : Array ℕ :=
  #[68, 0, 2, 0, 1, 1, 1, 0, 8, 11760]

private def bankG13 : Array ℕ :=
  #[64, 0, 1, 0, 1, 0, 3, 0, 12, 5664]

private def bankG14 : Array ℕ :=
  #[58, 0, 0, 0, 1, 0, 7, 1, 14, 52528]

private def bankG15 : Array ℕ :=
  #[59, 1, 0, 3, 1, 1, 3, 0, 13, 49560]

private def bankG16 : Array ℕ :=
  #[54, 0, 0, 2, 1, 0, 8, 0, 16, 45920]

private def bankG17 : Array ℕ :=
  #[47, 0, 0, 2, 1, 0, 12, 0, 19, 155680]

private def bankG18 : Array ℕ :=
  #[58, 0, 2, 2, 1, 2, 2, 1, 13, 30240]

private def bankG19 : Array ℕ :=
  #[53, 0, 1, 1, 1, 1, 5, 1, 18, 40080]

private def bankG20 : Array ℕ :=
  #[47, 0, 0, 1, 1, 1, 7, 1, 23, 128940]

private def bankG21 : Array ℕ :=
  #[50, 0, 1, 2, 1, 0, 5, 1, 21, 52416]

private def bankG22 : Array ℕ :=
  #[45, 0, 0, 1, 1, 0, 7, 1, 26, 17520]

private def bankG23 : Array ℕ :=
  #[38, 0, 0, 1, 1, 0, 10, 3, 28, 102648]

private def bankG24 : Array ℕ :=
  #[39, 1, 0, 4, 1, 0, 6, 2, 28, 94920]

private def bankG25 : Array ℕ :=
  #[34, 0, 0, 3, 1, 0, 10, 1, 32, 73080]

private def bankG26 : Array ℕ :=
  #[27, 0, 0, 4, 1, 0, 13, 1, 35, 251160]

private def bankG27 : Array ℕ :=
  #[62, 1, 10, 0, 1, 1, 0, 0, 6, 0]

private def bankG28 : Array ℕ :=
  #[59, 1, 8, 0, 1, 1, 0, 0, 11, 0]

private def bankG29 : Array ℕ :=
  #[54, 1, 5, 1, 1, 3, 0, 0, 16, 0]

private def bankG30 : Array ℕ :=
  #[57, 1, 8, 0, 1, 0, 0, 0, 14, 0]

private def bankG31 : Array ℕ :=
  #[52, 1, 6, 0, 1, 0, 1, 0, 20, 3360]

private def bankG32 : Array ℕ :=
  #[46, 2, 3, 1, 1, 1, 2, 1, 24, 15120]

private def bankG33 : Array ℕ :=
  #[48, 3, 6, 0, 1, 0, 1, 0, 22, 29400]

private def bankG34 : Array ℕ :=
  #[44, 1, 5, 0, 1, 0, 3, 0, 27, 14160]

private def bankG35 : Array ℕ :=
  #[37, 1, 2, 3, 1, 1, 4, 0, 32, 52920]

private def bankG36 : Array ℕ :=
  #[46, 0, 14, 0, 1, 4, 0, 0, 16, 0]

private def bankG37 : Array ℕ :=
  #[43, 0, 11, 0, 1, 2, 0, 0, 24, 0]

private def bankG38 : Array ℕ :=
  #[41, 0, 6, 0, 1, 2, 0, 0, 31, 0]

private def bankG39 : Array ℕ :=
  #[42, 0, 9, 0, 1, 2, 0, 0, 27, 0]

private def bankG40 : Array ℕ :=
  #[40, 0, 5, 0, 1, 1, 0, 0, 34, 0]

private def bankG41 : Array ℕ :=
  #[36, 0, 2, 0, 1, 1, 2, 1, 38, 23520]

private def bankG42 : Array ℕ :=
  #[36, 1, 3, 2, 1, 2, 0, 0, 36, 0]

private def bankG43 : Array ℕ :=
  #[33, 0, 1, 2, 1, 1, 2, 0, 41, 16800]

private def bankG44 : Array ℕ :=
  #[27, 0, 0, 3, 1, 1, 5, 0, 44, 69720]

private def bankG45 : Array ℕ :=
  #[35, 0, 5, 1, 1, 3, 0, 0, 36, 0]

private def bankG46 : Array ℕ :=
  #[32, 0, 2, 1, 1, 2, 1, 0, 42, 12600]

private def bankG47 : Array ℕ :=
  #[27, 0, 0, 2, 1, 2, 3, 0, 46, 74340]

private def bankG48 : Array ℕ :=
  #[30, 0, 2, 1, 1, 0, 2, 0, 45, 22680]

private def bankG49 : Array ℕ :=
  #[25, 0, 0, 1, 1, 0, 5, 0, 49, 16896]

private def bankG50 : Array ℕ :=
  #[19, 0, 0, 2, 1, 0, 7, 1, 51, 64512]

private def bankG51 : Array ℕ :=
  #[22, 1, 0, 1, 1, 0, 5, 0, 51, 108780]

private def bankG52 : Array ℕ :=
  #[17, 0, 0, 1, 1, 0, 8, 0, 54, 50880]

private def bankG53 : Array ℕ :=
  #[11, 0, 0, 3, 1, 0, 9, 0, 57, 161700]

private def bankG54 : Array ℕ :=
  #[30, 0, 10, 0, 1, 4, 0, 0, 36, 0]

private def bankG55 : Array ℕ :=
  #[27, 0, 7, 0, 1, 3, 0, 0, 43, 0]

private def bankG56 : Array ℕ :=
  #[23, 0, 4, 1, 1, 3, 0, 0, 49, 0]

private def bankG57 : Array ℕ :=
  #[25, 0, 7, 0, 1, 1, 0, 0, 47, 0]

private def bankG58 : Array ℕ :=
  #[21, 0, 4, 0, 1, 1, 1, 0, 53, 3360]

private def bankG59 : Array ℕ :=
  #[17, 0, 2, 1, 1, 1, 2, 1, 56, 15120]

private def bankG60 : Array ℕ :=
  #[19, 1, 3, 0, 1, 1, 1, 0, 55, 29400]

private def bankG61 : Array ℕ :=
  #[16, 0, 1, 0, 1, 1, 3, 0, 59, 14160]

private def bankG62 : Array ℕ :=
  #[11, 0, 0, 2, 1, 1, 4, 0, 62, 52920]

private def bankG63 : Array ℕ :=
  #[18, 0, 9, 0, 1, 4, 0, 0, 49, 0]

private def bankG64 : Array ℕ :=
  #[16, 0, 6, 0, 1, 0, 0, 0, 58, 0]

private def bankG65 : Array ℕ :=
  #[14, 0, 2, 0, 1, 0, 0, 0, 64, 0]

private def bankG66 : Array ℕ :=
  #[15, 0, 4, 0, 1, 2, 0, 0, 59, 0]

private def bankG67 : Array ℕ :=
  #[13, 0, 2, 0, 1, 0, 0, 0, 65, 0]

private def bankG68 : Array ℕ :=
  #[10, 0, 0, 0, 1, 0, 1, 1, 68, 11760]

private def bankG69 : Array ℕ :=
  #[10, 1, 0, 1, 1, 2, 0, 0, 66, 0]

private def bankG70 : Array ℕ :=
  #[8, 0, 0, 1, 1, 0, 1, 0, 70, 8400]

private def bankG71 : Array ℕ :=
  #[5, 0, 0, 1, 1, 0, 2, 0, 72, 20160]

private def bankG72 : Array ℕ :=
  #[9, 0, 2, 0, 1, 3, 0, 0, 66, 0]

private def bankG73 : Array ℕ :=
  #[7, 0, 1, 0, 1, 1, 0, 0, 71, 0]

private def bankG74 : Array ℕ :=
  #[5, 0, 0, 0, 1, 1, 0, 0, 74, 0]

private def bankG75 : Array ℕ :=
  #[6, 0, 1, 0, 1, 0, 0, 0, 73, 0]

private def bankG76 : Array ℕ :=
  #[4, 0, 0, 0, 1, 0, 0, 0, 76, 0]

private def bankG77 : Array ℕ :=
  #[2, 0, 0, 0, 1, 0, 0, 1, 77, 0]

private def bankG78 : Array ℕ :=
  #[2, 1, 0, 0, 1, 0, 0, 0, 77, 0]

private def bankG79 : Array ℕ :=
  #[1, 0, 0, 0, 1, 0, 0, 0, 79, 0]

private def bankG80 : Array ℕ :=
  #[0, 0, 0, 0, 1, 0, 0, 0, 80, 0]

private def bank (n : ℕ) : ℕ :=
  let bank : Fin 81 → Array ℕ :=
    ![bankG0, bankG1, bankG2, bankG3, bankG4, bankG5, bankG6, bankG7, bankG8, bankG9, bankG10,
      bankG11, bankG12, bankG13, bankG14, bankG15, bankG16, bankG17, bankG18, bankG19,
      bankG20, bankG21, bankG22, bankG23, bankG24, bankG25, bankG26, bankG27, bankG28,
      bankG29, bankG30, bankG31, bankG32, bankG33, bankG34, bankG35, bankG36, bankG37,
      bankG38, bankG39, bankG40, bankG41, bankG42, bankG43, bankG44, bankG45, bankG46,
      bankG47, bankG48, bankG49, bankG50, bankG51, bankG52, bankG53, bankG54, bankG55,
      bankG56, bankG57, bankG58, bankG59, bankG60, bankG61, bankG62, bankG63, bankG64,
      bankG65, bankG66, bankG67, bankG68, bankG69, bankG70, bankG71, bankG72, bankG73,
      bankG74, bankG75, bankG76, bankG77, bankG78, bankG79, bankG80];
  (bank (Fin.ofNat 81 (n / 10)))[n % 10]!

private def correct (n : ℕ) : Prop :=
  let x := Fin.ofNat 81 n;
  (∀ i : Fin 10, subtotal x i = bank (10 * n + i.val)) ∧
    ∀ y : Fin 81,
      kind x y = 6 →
        4 * den 1 y ≤ 7 * den 1 x ∧
          (4 * den 1 y = 7 * den 1 x ↔ x = 26 ∧ y = 37) ∧
            13 * den 2 x ≤ 16 * den 2 y ∧ (13 * den 2 x = 16 * den 2 y ↔ x = 23 ∧ y = 54)

private theorem allCC0 : ∀ t : Fin 3, correct (0 + t.val) := by unfold correct; decide +kernel

private theorem allCC1 : ∀ t : Fin 3, correct (3 + t.val) := by unfold correct; decide +kernel

private theorem allCC2 : ∀ t : Fin 3, correct (6 + t.val) := by unfold correct; decide +kernel

private theorem allCC3 : ∀ t : Fin 3, correct (9 + t.val) := by unfold correct; decide +kernel

private theorem allCC4 : ∀ t : Fin 3, correct (12 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC5 : ∀ t : Fin 3, correct (15 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC6 : ∀ t : Fin 3, correct (18 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC7 : ∀ t : Fin 3, correct (21 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC8 : ∀ t : Fin 3, correct (24 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC9 : ∀ t : Fin 3, correct (27 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC10 : ∀ t : Fin 3, correct (30 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC11 : ∀ t : Fin 3, correct (33 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC12 : ∀ t : Fin 3, correct (36 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC13 : ∀ t : Fin 3, correct (39 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC14 : ∀ t : Fin 3, correct (42 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC15 : ∀ t : Fin 3, correct (45 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC16 : ∀ t : Fin 3, correct (48 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC17 : ∀ t : Fin 3, correct (51 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC18 : ∀ t : Fin 3, correct (54 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC19 : ∀ t : Fin 3, correct (57 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC20 : ∀ t : Fin 3, correct (60 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC21 : ∀ t : Fin 3, correct (63 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC22 : ∀ t : Fin 3, correct (66 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC23 : ∀ t : Fin 3, correct (69 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC24 : ∀ t : Fin 3, correct (72 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC25 : ∀ t : Fin 3, correct (75 + t.val) := by
  unfold correct
  decide +kernel

private theorem allCC26 : ∀ t : Fin 3, correct (78 + t.val) := by
  unfold correct
  decide +kernel

private theorem allC (n : ℕ) (hn : n ≤ 80) : correct n := by
  let b : Fin 27 := ⟨n / 3, by omega⟩; let t : Fin 3 := Fin.ofNat 3 n;
  have h : ∀ b : Fin 27, correct (3 * b.val + t.val) := by
    intro b; fin_cases b
    · exact allCC0 t
    · exact allCC1 t
    · exact allCC2 t
    · exact allCC3 t
    · exact allCC4 t
    · exact allCC5 t
    · exact allCC6 t
    · exact allCC7 t
    · exact allCC8 t
    · exact allCC9 t
    · exact allCC10 t
    · exact allCC11 t
    · exact allCC12 t
    · exact allCC13 t
    · exact allCC14 t
    · exact allCC15 t
    · exact allCC16 t
    · exact allCC17 t
    · exact allCC18 t
    · exact allCC19 t
    · exact allCC20 t
    · exact allCC21 t
    · exact allCC22 t
    · exact allCC23 t
    · exact allCC24 t
    · exact allCC25 t
    · exact allCC26 t
  have e : 3 * b.val + t.val = n := by change 3 * (n / 3) + n % 3 = n; omega
  exact e ▸ h b

private theorem oneC (x : Fin 81) :
    (∀ i : Fin 10, subtotal x i = bank (10 * x.val + i.val)) ∧
      (∀ y : Fin 81,
        kind x y = 6 →
          4 * den 1 y ≤ 7 * den 1 x ∧
            (4 * den 1 y = 7 * den 1 x ↔ x = 26 ∧ y = 37) ∧
              13 * den 2 x ≤ 16 * den 2 y ∧
                (13 * den 2 x = 16 * den 2 y ↔ x = 23 ∧ y = 54)) := by
  have h := allC x.val (by have z := x.isLt; omega)
  simpa only [correct, Fin.ofNat_val_eq_self] using h

private theorem totalC (i : Fin 10) :
    total i = ((List.finRange 81).map (fun x : Fin 81 ↦ bank (10 * x.val + i.val))).sum := by
  unfold total; simp only [(oneC _).1]

private theorem countsC :
    ∀ i : Fin 10, total i = ![2961, 20, 193, 66, 81, 66, 193, 20, 2961, 2270524] i := by
  intro i; rw [totalC]; fin_cases i <;> decide +kernel

/-- **Classify exact order reversals for four-prime quadratic Euler products**

This is a finite probability model, not a statement about L-values. At each of the primes
$p=2,3,5,7$ choose a sign $x_p$ in $\{-1,0,1\}$ independently. Its weight is $1/(p+1)$ at zero
and $p/(2p+2)$ at either other sign. Draw $x$ and $y$ independently, and put $E_s(x)=\prod_p
p^s/(p^s-x_p)$. Each state's weight has denominator 9216
before cancellation.

Of the 6561 pairs, 193 have $E_1(x)>E_1(y)$ and $E_2(x) < E_2(y)$, of total weight
$567631/21233664$. Sorting each comparison as less, equal or greater gives counts
$2961,20,193;\ 66,81,66;\ 193,20,2961$. For a reversal in the stated direction,
$E_1(x)/E_1(y)\le7/4$, with equality only at $x=(-1,1,1,1)$ and $y=(0,0,-1,0)$. Also
$E_2(y)/E_2(x)\le16/13$, with equality only at $x=(-1,1,0,1)$ and $y=(1,-1,-1,-1)$. Both
bounds are attained.

Source: Kannan Soundararajan, [*The distribution of values of zeta and L-functions*](https://arxiv.org/pdf/2112.03389#page=3)
§1, pp. 3–4, finite local Euler factors and the three-valued variables before (1.1),
arXiv:2112.03389v1, 6 December 2021. The four-prime ordering, reversal mass, and equality
cases are derived here. -/
public theorem exact_order_reversals_for_four_prime_quadratic_euler_products :
    let pr (i : Fin 4) : ℕ := ![2, 3, 5, 7] i
    let digit (x : Fin 81) (i : Fin 4) : ℕ := x.val / (3 ^ (3 - i.val)) % 3
    let den (s : ℕ) (x : Fin 81) : ℕ := ∏ i : Fin 4, (pr i ^ s + 1 - digit x i)
    let wt (x : Fin 81) : ℕ := ∏ i : Fin 4, if digit x i = 1 then 2 else pr i
    let cmpC (a b : ℕ) : ℕ := if a < b then 0 else if a = b then 1 else 2
    let kind (x y : Fin 81) : ℕ := 3 * cmpC (den 1 y) (den 1 x) + cmpC (den 2 y) (den 2 x)
    let subtotal (x : Fin 81) (i : Fin 10) : ℕ :=
      ((List.finRange 81).map
          (fun y ↦
            if i.val = 9 then (if kind x y = 6 then wt x * wt y else 0)
            else (if kind x y = i.val then 1 else 0))).sum
    let total (i : Fin 10) : ℕ := ((List.finRange 81).map (fun x ↦ subtotal x i)).sum
    (∀ i : Fin 10, total i = ![2961, 20, 193, 66, 81, 66, 193, 20, 2961, 2270524] i) ∧
      (((List.finRange 81).map wt).sum = 9216) ∧
        ((total 9 : ℚ) / 9216 ^ 2 = 567631 / 21233664) ∧
          kind 26 37 = 6 ∧
            kind 23 54 = 6 ∧
              ∀ x : Fin 81,
                ∀ y : Fin 81,
                  kind x y = 6 →
                    4 * den 1 y ≤ 7 * den 1 x ∧
                      (4 * den 1 y = 7 * den 1 x ↔ x = 26 ∧ y = 37) ∧
                        13 * den 2 x ≤ 16 * den 2 y ∧
                          (13 * den 2 x = 16 * den 2 y ↔ x = 23 ∧ y = 54) := by
  intro pr digit den wt cmpC kind subtotal total
  refine
    ⟨countsC, by decide +kernel, ?_, by decide +kernel, by decide +kernel, fun x ↦ (oneC x).2⟩
  change ((MetaMathlibExt.total 9 : ℕ) : ℚ) / 9216 ^ 2 = 567631 / 21233664
  rw [countsC]; norm_num

end MetaMathlibExt
