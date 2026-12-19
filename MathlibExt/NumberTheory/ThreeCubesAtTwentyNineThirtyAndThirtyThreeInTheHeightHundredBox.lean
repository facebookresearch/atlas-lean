/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Three cubes at 29, 30 and 33 in the height-100 box -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def box (x y z : ℤ) : Prop :=
  -100 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ 100

private def size : Fin 5 → ℕ :=
  ![9, 27, 81, 243, 729]

private noncomputable def loc (m k : ℕ) : ℕ :=
  Nat.card
    { p : Fin m × Fin m × Fin m // (p.1.val ^ 3 + p.2.1.val ^ 3 + p.2.2.val ^ 3) % m = k % m }

private def known (x y z : ℤ) : Prop :=
  (x = -20 ∧ y = 13 ∧ z = 18) ∨ (x = -3 ∧ y = -2 ∧ z = 4) ∨ (x = 1 ∧ y = 1 ∧ z = 3)

private def centered (x : Fin 201) : ℤ :=
  x.val - 100

private def rootC (z : ℤ) : ℤ :=
  let n : ℕ := (z % 257).toNat;
  let a : Fin 17 → ℕ :=
    ![172995831200134550457758365981551125860, 339563727746360500250205501710625751636,
      254461757136646927835736421630265751807, 225600106206409852113984532736670539325,
      110321684626417126153530423019470920296, 40624511368459341533136041458577709905,
      162451597449763281013647422232550899611, 29567083811137782180162851486381880319,
      339973125500790400100760667635122865220, 67786938287671765744710049225644113685,
      69712349045179800550083576457046142463, 4750932452170228019568524854300145581,
      53166478165458436298303116990417428654, 113925037211783756118292763692010933034,
      15587772385468798286694289250703114064, 144881401135974593697154043726759621766, 99];
  ((((a (Fin.ofNat 17 (n / 16))) >>> (8 * (n % 16))) % 256 : ℕ) : ℤ) - 100

private theorem recoverC : ∀ t : Fin 201, rootC ((centered t) ^ 3) = centered t := by
  decide +kernel

private def testC (x y k : ℤ) : Prop :=
  let h := k - x ^ 3 - y ^ 3;
  let z := rootC h;
  (x ≤ y ∧ y ≤ z ∧ z ≤ 100 ∧ z ^ 3 = h) → (k = 29 ∧ known x y z)

private def possible (h : ℤ) : Bool :=
  let n : ℕ := (h % 819).toNat;
  let v : Fin 13 → ℕ :=
    ![134217987, 2323857442284240897, 4620693226272063488, 1152921504623624192,
      2251801961168912, 432345567457181696, 432345564227567616, 271581184, 36169534508367873,
      4620693217816346624, 2323857407723438080, 2251799864082432, 1134696016642048];
  (v (Fin.ofNat 13 (n / 64))).testBit (n % 64)

private theorem poss : ∀ z : Fin 201, possible ((centered z) ^ 3) = true := by decide +kernel

private def pass (x y k : ℤ) : Bool :=
  let h := k - x ^ 3 - y ^ 3;
  let z := rootC h;
  !possible h ||
      !(decide (x ≤ y) && decide (y ≤ z) && decide (z ≤ 100) && decide (z ^ 3 = h)) ||
    (k == 29 &&
      decide (x = -20 ∧ y = 13 ∧ z = 18 ∨ x = -3 ∧ y = -2 ∧ z = 4 ∨ x = 1 ∧ y = 1 ∧ z = 3))

private theorem passC (x y k : ℤ) (ok : possible (k - x ^ 3 - y ^ 3) = true)
    (h : pass x y k = true) : testC x y k := by
  unfold testC known pass at *
  simp_all only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not,
    beq_iff_eq];
  tauto

private def blockOK (i k : ℕ) : Bool :=
  (List.range 5).all
    (fun a ↦
      (List.range 201).all (fun b ↦ pass (((5 * i + a : ℕ) : ℤ) - 100) ((b : ℤ) - 100) k))

private theorem boxBlock0 : blockOK 0 29 = true ∧ blockOK 0 30 = true ∧ blockOK 0 33 = true :=
  by decide +kernel

private theorem boxBlock1 : blockOK 1 29 = true ∧ blockOK 1 30 = true ∧ blockOK 1 33 = true :=
  by decide +kernel

private theorem boxBlock2 : blockOK 2 29 = true ∧ blockOK 2 30 = true ∧ blockOK 2 33 = true :=
  by decide +kernel

private theorem boxBlock3 : blockOK 3 29 = true ∧ blockOK 3 30 = true ∧ blockOK 3 33 = true :=
  by decide +kernel

private theorem boxBlock4 : blockOK 4 29 = true ∧ blockOK 4 30 = true ∧ blockOK 4 33 = true :=
  by decide +kernel

private theorem boxBlock5 : blockOK 5 29 = true ∧ blockOK 5 30 = true ∧ blockOK 5 33 = true :=
  by decide +kernel

private theorem boxBlock6 : blockOK 6 29 = true ∧ blockOK 6 30 = true ∧ blockOK 6 33 = true :=
  by decide +kernel

private theorem boxBlock7 : blockOK 7 29 = true ∧ blockOK 7 30 = true ∧ blockOK 7 33 = true :=
  by decide +kernel

private theorem boxBlock8 : blockOK 8 29 = true ∧ blockOK 8 30 = true ∧ blockOK 8 33 = true :=
  by decide +kernel

private theorem boxBlock9 : blockOK 9 29 = true ∧ blockOK 9 30 = true ∧ blockOK 9 33 = true :=
  by decide +kernel

private theorem boxBlock10 :
    blockOK 10 29 = true ∧ blockOK 10 30 = true ∧ blockOK 10 33 = true := by decide +kernel

private theorem boxBlock11 :
    blockOK 11 29 = true ∧ blockOK 11 30 = true ∧ blockOK 11 33 = true := by decide +kernel

private theorem boxBlock12 :
    blockOK 12 29 = true ∧ blockOK 12 30 = true ∧ blockOK 12 33 = true := by decide +kernel

private theorem boxBlock13 :
    blockOK 13 29 = true ∧ blockOK 13 30 = true ∧ blockOK 13 33 = true := by decide +kernel

private theorem boxBlock14 :
    blockOK 14 29 = true ∧ blockOK 14 30 = true ∧ blockOK 14 33 = true := by decide +kernel

private theorem boxBlock15 :
    blockOK 15 29 = true ∧ blockOK 15 30 = true ∧ blockOK 15 33 = true := by decide +kernel

private theorem boxBlock16 :
    blockOK 16 29 = true ∧ blockOK 16 30 = true ∧ blockOK 16 33 = true := by decide +kernel

private theorem boxBlock17 :
    blockOK 17 29 = true ∧ blockOK 17 30 = true ∧ blockOK 17 33 = true := by decide +kernel

private theorem boxBlock18 :
    blockOK 18 29 = true ∧ blockOK 18 30 = true ∧ blockOK 18 33 = true := by decide +kernel

private theorem boxBlock19 :
    blockOK 19 29 = true ∧ blockOK 19 30 = true ∧ blockOK 19 33 = true := by decide +kernel

private theorem boxBlock20 :
    blockOK 20 29 = true ∧ blockOK 20 30 = true ∧ blockOK 20 33 = true := by decide +kernel

private theorem boxBlock21 :
    blockOK 21 29 = true ∧ blockOK 21 30 = true ∧ blockOK 21 33 = true := by decide +kernel

private theorem boxBlock22 :
    blockOK 22 29 = true ∧ blockOK 22 30 = true ∧ blockOK 22 33 = true := by decide +kernel

private theorem boxBlock23 :
    blockOK 23 29 = true ∧ blockOK 23 30 = true ∧ blockOK 23 33 = true := by decide +kernel

private theorem boxBlock24 :
    blockOK 24 29 = true ∧ blockOK 24 30 = true ∧ blockOK 24 33 = true := by decide +kernel

private theorem boxBlock25 :
    blockOK 25 29 = true ∧ blockOK 25 30 = true ∧ blockOK 25 33 = true := by decide +kernel

private theorem boxBlock26 :
    blockOK 26 29 = true ∧ blockOK 26 30 = true ∧ blockOK 26 33 = true := by decide +kernel

private theorem boxBlock27 :
    blockOK 27 29 = true ∧ blockOK 27 30 = true ∧ blockOK 27 33 = true := by decide +kernel

private theorem boxBlock28 :
    blockOK 28 29 = true ∧ blockOK 28 30 = true ∧ blockOK 28 33 = true := by decide +kernel

private theorem boxBlock29 :
    blockOK 29 29 = true ∧ blockOK 29 30 = true ∧ blockOK 29 33 = true := by decide +kernel

private theorem boxBlock30 :
    blockOK 30 29 = true ∧ blockOK 30 30 = true ∧ blockOK 30 33 = true := by decide +kernel

private theorem boxBlock31 :
    blockOK 31 29 = true ∧ blockOK 31 30 = true ∧ blockOK 31 33 = true := by decide +kernel

private theorem boxBlock32 :
    blockOK 32 29 = true ∧ blockOK 32 30 = true ∧ blockOK 32 33 = true := by decide +kernel

private theorem boxBlock33 :
    blockOK 33 29 = true ∧ blockOK 33 30 = true ∧ blockOK 33 33 = true := by decide +kernel

private theorem boxBlock34 :
    blockOK 34 29 = true ∧ blockOK 34 30 = true ∧ blockOK 34 33 = true := by decide +kernel

private theorem boxBlock35 :
    blockOK 35 29 = true ∧ blockOK 35 30 = true ∧ blockOK 35 33 = true := by decide +kernel

private theorem boxBlock36 :
    blockOK 36 29 = true ∧ blockOK 36 30 = true ∧ blockOK 36 33 = true := by decide +kernel

private theorem boxBlock37 :
    blockOK 37 29 = true ∧ blockOK 37 30 = true ∧ blockOK 37 33 = true := by decide +kernel

private theorem boxBlock38 :
    blockOK 38 29 = true ∧ blockOK 38 30 = true ∧ blockOK 38 33 = true := by decide +kernel

private theorem boxBlock39 :
    blockOK 39 29 = true ∧ blockOK 39 30 = true ∧ blockOK 39 33 = true := by decide +kernel

private theorem boxBlock40 :
    blockOK 40 29 = true ∧ blockOK 40 30 = true ∧ blockOK 40 33 = true := by decide +kernel

private theorem allC :
    ∀ i : Fin 41,
      blockOK i.val 29 = true ∧ blockOK i.val 30 = true ∧ blockOK i.val 33 = true := by
  intro i; fin_cases i
  · exact boxBlock0
  · exact boxBlock1
  · exact boxBlock2
  · exact boxBlock3
  · exact boxBlock4
  · exact boxBlock5
  · exact boxBlock6
  · exact boxBlock7
  · exact boxBlock8
  · exact boxBlock9
  · exact boxBlock10
  · exact boxBlock11
  · exact boxBlock12
  · exact boxBlock13
  · exact boxBlock14
  · exact boxBlock15
  · exact boxBlock16
  · exact boxBlock17
  · exact boxBlock18
  · exact boxBlock19
  · exact boxBlock20
  · exact boxBlock21
  · exact boxBlock22
  · exact boxBlock23
  · exact boxBlock24
  · exact boxBlock25
  · exact boxBlock26
  · exact boxBlock27
  · exact boxBlock28
  · exact boxBlock29
  · exact boxBlock30
  · exact boxBlock31
  · exact boxBlock32
  · exact boxBlock33
  · exact boxBlock34
  · exact boxBlock35
  · exact boxBlock36
  · exact boxBlock37
  · exact boxBlock38
  · exact boxBlock39
  · exact boxBlock40

private theorem piece (i k : ℕ) (a : Fin 5) (j : Fin 201) (h : blockOK i k = true) :
    possible ((k : ℤ) - (((5 * i + a.val : ℕ) : ℤ) - 100) ^ 3 - (centered j) ^ 3) = true →
      testC (((5 * i + a.val : ℕ) : ℤ) - 100) (centered j) k := by
  intro ok; unfold blockOK at h
  exact
    passC _ _ _ ok
      (List.all_eq_true.mp (List.all_eq_true.mp h a.val (List.mem_range.mpr a.isLt)) j.val
        (List.mem_range.mpr j.isLt))

private theorem boxC (x y z : ℤ) (hx : box x y z) (k : ℤ) (hk : k = 29 ∨ k = 30 ∨ k = 33)
    (eq : x ^ 3 + y ^ 3 + z ^ 3 = k) : k = 29 ∧ known x y z := by
  rcases hx with ⟨xl, xy, yz, zu⟩; let i : Fin 201 := ⟨(x + 100).toNat, by omega⟩;
  let j : Fin 201 := ⟨(y + 100).toNat, by omega⟩;
  let l : Fin 201 := ⟨(z + 100).toNat, by omega⟩
  have xx : centered i = x := by unfold centered i; simp; omega
  have yy : centered j = y := by unfold centered j; simp; omega
  have zz : centered l = z := by unfold centered l; simp; omega
  let b : Fin 41 := ⟨i.val / 5, by omega⟩;
  let a : Fin 5 := ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩; have h := allC b
  have oks : possible (k - x ^ 3 - y ^ 3) = true := by
    rw [show k - x ^ 3 - y ^ 3 = z ^ 3 by linarith, ← zz]; exact poss l
  have ck : possible (k - x ^ 3 - y ^ 3) = true → testC x y k := by
    have v : ((5 * b.val + a.val : ℕ) : ℤ) - 100 = x := by
      change ((5 * (i.val / 5) + i.val % 5 : ℕ) : ℤ) - 100 = x;
      rw [Nat.add_comm, Nat.mod_add_div]; exact xx
    rcases hk with h1 | h1 | h1 <;> rw [h1]
    · simpa only [Nat.cast_ofNat, v, yy] using piece _ _ a j h.1
    · simpa only [Nat.cast_ofNat, v, yy] using piece _ _ a j h.2.1
    · simpa only [Nat.cast_ofNat, v, yy] using piece _ _ a j h.2.2
  have rr : rootC (k - x ^ 3 - y ^ 3) = z := by
    rw [show k - x ^ 3 - y ^ 3 = z ^ 3 by linarith, ← zz, recoverC]
  have ct := ck oks
  unfold testC at ct; dsimp only at ct; rw [rr] at ct; exact ct ⟨xy, yz, zu, by linarith⟩

private def wt (n t : ℕ) : ℕ :=
  if t % 9 = 1 ∨ t % 9 = 8 then 3
  else
    if t % 27 ≠ 0 then 0
    else
      if n ≤ 27 then n / 3
      else
        if n = 81 then 9
        else if t / 27 % 9 = 1 ∨ t / 27 % 9 = 8 then 27 else if t = 0 then n / 9 else 0

private def bins (n : ℕ) : List (Fin n) :=
  (List.finRange n).filter (fun t ↦ wt n t.val ≠ 0)

private def agg {n : ℕ} (f : Fin n → ℕ) :=
  ((bins n).map (fun t ↦ wt n t.val * f t)).sum

private theorem compress {n : ℕ} (l : List (Fin n)) (f : Fin n → ℕ) :
    ((l.flatMap (fun t ↦ List.replicate (wt n t.val) t)).map f).sum =
      (l.map (fun t ↦ wt n t.val * f t)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp [List.flatMap_cons, List.sum_append, List.map_replicate, List.sum_replicate, ih]

private theorem trim {n : ℕ} (l : List (Fin n)) (f : Fin n → ℕ) :
    ((l.filter (fun t ↦ wt n t.val ≠ 0)).map (fun t ↦ wt n t.val * f t)).sum =
      (l.map (fun t ↦ wt n t.val * f t)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : wt n x.val = 0 <;> simp_all

private def samples (n : ℕ) :=
  (List.finRange n).map (fun x ↦ x ^ 3)

private def expanded (n : ℕ) :=
  (bins n).flatMap (fun t ↦ List.replicate (wt n t.val) t)

private def reorder {n : ℕ} : ℕ → List (Fin n) → List (Fin n)
  | 0, l => l
  | k + 1, l =>
    let p := fun a : Fin n ↦ a.val.testBit k;
    reorder k (l.filter p) ++ reorder k (l.filter (fun x ↦ !p x))

private theorem orderPerm {n : ℕ} (k : ℕ) (l : List (Fin n)) : (reorder k l).Perm l := by
  induction k generalizing l with
  | zero => exact List.Perm.refl _
  | succ k ih => exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

private theorem permC (i : Fin 5) : (samples (size i)).Perm (expanded (size i)) := by
  have h : reorder 10 (samples (size i)) = reorder 10 (expanded (size i)) := by
    fin_cases i <;> decide +kernel
  have h1 := (orderPerm 10 (samples (size i))).symm
  rw [h] at h1; exact h1.trans (orderPerm 10 (expanded (size i)))

private theorem aggC (i : Fin 5) (f : Fin (size i) → ℕ) :
    (∑ x : Fin (size i), f (x ^ 3)) = agg f := by
  have h := ((permC i).map f).sum_eq
  unfold samples expanded at h; rw [compress] at h; unfold agg;
  rw [← h, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]; rfl

private theorem aggVal {n : ℕ} (f : Fin n → ℕ) : agg f = ∑ t : Fin n, wt n t.val * f t := by
  unfold agg bins; rw [trim, ← List.ofFn_eq_map, List.sum_ofFn]

private instance nonZero (i : Fin 5) : NeZero (size i) :=
  ⟨(by decide +kernel : ∀ j : Fin 5, size j ≠ 0) i⟩

private theorem countI (i : Fin 5) (k : ℕ) :
    let n := size i;
    loc n k =
      agg (fun a : Fin n ↦ agg (fun b : Fin n ↦ wt n ((Fin.ofNat n k - a - b).val))) := by
  intro n; let nz : NeZero n := nonZero i; unfold loc;
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type];
  simp_rw [Fintype.sum_prod_type];
  have eq (a b c : Fin n) :
    (a.val ^ 3 + b.val ^ 3 + c.val ^ 3) % n = k % n ↔ c ^ 3 = Fin.ofNat n k - a ^ 3 - b ^ 3 := by
    have g : (a ^ 3 + b ^ 3 + c ^ 3).val = (a.val ^ 3 + b.val ^ 3 + c.val ^ 3) % n := by
      simp only [Fin.val_add, Fin.val_pow, Nat.mod_add_mod, Nat.add_mod_mod]
    rw [← g, ← Fin.val_ofNat n k, Fin.val_eq_val]; rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq];
    constructor <;> intro h <;> convert h using 1 <;> abel
  simp_rw [eq];
  have inn (t : Fin n) : (∑ z : Fin n, if z ^ 3 = t then 1 else 0) = wt n t.val := by
    rw [aggC i (fun z ↦ if z = t then 1 else 0), aggVal]; simp [mul_ite, n]
  simp_rw [inn];
  calc
    _ = ∑ x : Fin n, agg (fun b : Fin n ↦ wt n (Fin.ofNat n k - x ^ 3 - b).val) := by
      apply sum_congr rfl; intro x _;
      exact aggC i (fun b ↦ wt n (Fin.ofNat n k - x ^ 3 - b).val)
    _ = _ := aggC i (fun a ↦ agg (fun b : Fin n ↦ wt n (Fin.ofNat n k - a - b).val))

private def ac (i : Fin 5) (k : ℕ) :=
  agg
    (fun a : Fin (size i) ↦
      agg (fun b : Fin (size i) ↦ wt (size i) ((Fin.ofNat (size i) k - a - b).val)))

private theorem weightedValues (i : Fin 5) :
    ac i 29 = (size i) ^ 2 ∧ ac i 30 = (size i) ^ 2 / 3 ∧ ac i 33 = (size i) ^ 2 / 3 := by
  fin_cases i <;> decide +kernel

/-- **Three cubes at 29, 30 and 33 in the height-100 box**

Within $-100\le x\le y\le z\le100$, the equation $x^3+y^3+z^3=29$ has exactly the
solutions $(-20,13,18),(-3,-2,4),(1,1,3)$. Neither $30$ nor $33$ occurs in this box.
The box count for $33$ makes no claim about large solutions. For $30$, a solution
outside the box is $(-283059965,-2218888517,2220422932)$.

For each $m=9,27,81,243,729$, the numbers of ordered residue triples whose cubes sum
to $29,30,33$ modulo $m$ are $m^2,m^2/3,m^2/3$, respectively. No ordering or height
condition is imposed on these residue triples.

Source: Bjorn Poonen, [Undecidability in number theory](https://math.mit.edu/~poonen/papers/h10_notices.pdf#page=1),
author's version, pp. 1–2, the opening equations and Example 4. The exhaustive box
classification and congruence multiplicities are derived here. -/
public theorem three_cubes_at_twenty_nine_thirty_and_thirty_three_in_the_height_hundred_box :
    let box (x y z : ℤ) : Prop := -100 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ 100
    let size : Fin 5 → ℕ := ![9, 27, 81, 243, 729]
    let loc (m k : ℕ) : ℕ :=
      Nat.card
        { p : Fin m × Fin m × Fin m //
          (p.1.val ^ 3 + p.2.1.val ^ 3 + p.2.2.val ^ 3) % m = k % m }
    (∀ x y z : ℤ,
        box x y z →
          (x ^ 3 + y ^ 3 + z ^ 3 = 29 ↔
              (x = -20 ∧ y = 13 ∧ z = 18) ∨
                (x = -3 ∧ y = -2 ∧ z = 4) ∨ (x = 1 ∧ y = 1 ∧ z = 3)) ∧
            x ^ 3 + y ^ 3 + z ^ 3 ≠ 30 ∧ x ^ 3 + y ^ 3 + z ^ 3 ≠ 33) ∧
      ((-283059965 : ℤ) ^ 3 + (-2218888517) ^ 3 + 2220422932 ^ 3 = 30) ∧
        ∀ i : Fin 5,
          let m := size i;
          loc m 29 = m ^ 2 ∧ loc m 30 = m ^ 2 / 3 ∧ loc m 33 = m ^ 2 / 3 := by
  intro box size loc
  refine ⟨?_, by norm_num, ?_⟩
  · intro x y z h; refine ⟨⟨fun eq ↦ (boxC x y z h 29 (Or.inl rfl) eq).2, ?_⟩, ?_, ?_⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
    · intro eq; have bad : (30 : ℤ) = 29 := (boxC x y z h 30 (Or.inr (Or.inl rfl)) eq).1;
      norm_num at bad
    · intro eq; have bad : (33 : ℤ) = 29 := (boxC x y z h 33 (Or.inr (Or.inr rfl)) eq).1;
      norm_num at bad
  · intro i m;
    change
      MetaMathlibExt.loc (MetaMathlibExt.size i) 29 = _ ∧
        MetaMathlibExt.loc (MetaMathlibExt.size i) 30 = _ ∧
          MetaMathlibExt.loc (MetaMathlibExt.size i) 33 = _;
    rw [countI i, countI i, countI i]; exact weightedValues i

end MetaMathlibExt
