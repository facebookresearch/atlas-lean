/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Fibers of a ternary quadratic form at three
-/

namespace TernaryThreeDensity
open Finset
private abbrev Vec (m : ℕ) :=
  Fin m × Fin m × Fin m

private def split (m p : ℕ) : Vec (p * m) ≃ Vec m × Vec p :=
  ((finProdFinEquiv (m := p) (n := m)).symm.prodCongr
        ((finProdFinEquiv (m := p) (n := m)).symm.prodCongr
          (finProdFinEquiv (m := p) (n := m)).symm)).trans
    { toFun := fun ((a, b), (c, d), (e, f)) => ((b, d, f), (a, c, e)),
      invFun := fun ((b, d, f), (a, c, e)) => ((a, b), (c, d), (e, f)),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

private abbrev C :=
  ℕ × ℕ × ℕ

private def eval (c : C) (x y z : ℕ) : ℕ :=
  c.1 * x ^ 2 + c.2.1 * y ^ 2 + c.2.2 * z ^ 2

private def count (c : C) (k t : ℕ) : ℕ :=
  ∑ v : Vec (3 ^ k), if eval c v.1.val v.2.1.val v.2.2.val ≡ t [MOD 3 ^ k] then 1 else 0

private def unit (a x : Vec 3) : ℕ :=
  (a.1.val * x.1.val + a.2.1.val * x.2.1.val + a.2.2.val * x.2.2.val) % 3

private lemma linear :
    ∀ a : Vec 3,
      a ≠ (0, 0, 0) →
        ∀ t : Fin 3,
          ((univ : Finset (Vec 3)).filter fun x => unit a x = t.val).card = 9 :=
  by decide +kernel

private lemma lift (c : C) (k t : ℕ) (hk : 0 < k) (ht : ¬3 ∣ t) :
    count c (k + 1) t = 9 * count c k t := by
  let M := 3 ^ k; have mp : 0 < M := pow_pos (by decide) _
  have d : 3 ∣ M := dvd_pow_self _ hk.ne'; unfold count; rw [pow_succ']
  change
    (∑ v : Vec (3 * M),
        if eval c v.1.val v.2.1.val v.2.2.val ≡ t [MOD 3 * M] then 1 else 0) =
      _
  let pred (x y z : ℕ) : ℕ := if eval c x y z ≡ t [MOD 3 * M] then 1 else 0
  change (∑ v : Vec (3 * M), pred v.1.val v.2.1.val v.2.2.val) = _
  rw [←
    ((split M 3).symm).sum_comp (fun v : Vec (3 * M) => pred v.1.val v.2.1.val v.2.2.val),
    Fintype.sum_prod_type]
  rw [mul_sum]; apply sum_congr rfl; intro v _; obtain ⟨x, y, z⟩ := v
  let u := eval c x.val y.val z.val
  let l (i j k : ℕ) : ℕ :=
    2 * (c.1 * x.val) * i + 2 * (c.2.1 * y.val) * j + 2 * (c.2.2 * z.val) * k
  have taylor (i j k : ℕ) :
    eval c (x.val + M * i) (y.val + M * j) (z.val + M * k) ≡ u + M * l i j k [MOD
      3 * M] := by
    obtain ⟨a, e⟩ := d; apply Nat.modEq_iff_dvd.mpr; refine ⟨-(a : ℤ) * eval c i j k, ?_⟩
    dsimp [eval, u, l]; have ee : (M : ℤ) = 3 * a := by exact_mod_cast e
    linear_combination -(M : ℤ) * ((c.1 : ℤ) * i ^ 2 + c.2.1 * j ^ 2 + c.2.2 * k ^ 2) * ee
  change
    (∑ w : Vec 3,
        pred (x.val + M * w.1.val) (y.val + M * w.2.1.val) (z.val + M * w.2.2.val)) =
      9 * (if u ≡ t [MOD M] then 1 else 0)
  by_cases base : u ≡ t [MOD M]
  · have q : ∃ a : ℤ, (t : ℤ) - (u : ℤ) = (M : ℤ) * a := Nat.modEq_iff_dvd.mp base
    obtain ⟨a, ha⟩ := q
    let e (v : ℕ) : Fin 3 := ⟨v % 3, by omega⟩
    let coeff : Vec 3 :=
      (e (2 * (c.1 * x.val)), e (2 * (c.2.1 * y.val)), e (2 * (c.2.2 * z.val)))
    let r : Fin 3 := ⟨(a % 3).toNat, by omega⟩
    have ne : coeff ≠ (0, 0, 0) := by
      intro h; have h1 := congrArg (fun v : Vec 3 => v.1.val) h
      have h2 := congrArg (fun v : Vec 3 => v.2.1.val) h
      have h3 := congrArg (fun v : Vec 3 => v.2.2.val) h
      change (2 * (c.1 * x.val)) % 3 = 0 at h1
      change (2 * (c.2.1 * y.val)) % 3 = 0 at h2
      change (2 * (c.2.2 * z.val)) % 3 = 0 at h3; apply ht
      have e : 3 ∣ u := by
        dsimp [u, eval]
        rw [pow_two, pow_two, pow_two, ← mul_assoc, ← mul_assoc, ← mul_assoc]
        exact
          dvd_add
            (dvd_add (dvd_mul_of_dvd_left (by omega) _)
              (dvd_mul_of_dvd_left (by omega) _))
            (dvd_mul_of_dvd_left (by omega) _)
      exact
        Nat.modEq_zero_iff_dvd.mp
          ((base.of_dvd d).symm.trans (Nat.modEq_zero_iff_dvd.mpr e))
    have relation (i j k : Fin 3) :
      pred (x.val + M * i.val) (y.val + M * j.val) (z.val + M * k.val) =
        if unit coeff (i, j, k) = r.val then 1 else 0 := by
      unfold pred
      have h :
        (eval c (x.val + M * i.val) (y.val + M * j.val) (z.val + M * k.val) ≡ t [MOD
            3 * M]) ↔
          unit coeff (i, j, k) = r.val := by
        have trans :
          (eval c (x.val + M * i.val) (y.val + M * j.val) (z.val + M * k.val) ≡ t [MOD
              3 * M]) ↔
            u + M * l i.val j.val k.val ≡ t [MOD 3 * M] :=
          ⟨fun v => (taylor ..).symm.trans v, fun v => (taylor ..).trans v⟩
        rw [trans, Nat.modEq_iff_dvd]; push_cast
        rw [show
            (t : ℤ) - ((u : ℤ) + M * (l i.val j.val k.val)) =
              M * (a - l i.val j.val k.val)
            by linear_combination ha,
          mul_comm (3 : ℤ),
          Int.mul_dvd_mul_iff_left (show (M : ℤ) ≠ 0 by exact_mod_cast mp.ne'), ←
          Int.modEq_iff_dvd]
        have eq : unit coeff (i, j, k) = (l i.val j.val k.val) % 3 := by
          exact
            (((Nat.mod_modEq (2 * (c.1 * x.val)) 3).mul_right i.val).add
                  ((Nat.mod_modEq (2 * (c.2.1 * y.val)) 3).mul_right j.val)).add
              ((Nat.mod_modEq (2 * (c.2.2 * z.val)) 3).mul_right k.val)
        dsimp only [r]; rw [eq]; change (l i.val j.val k.val : ℤ) % 3 = a % 3 ↔ _; omega
      by_cases v : unit coeff (i, j, k) = r.val
      · simp [v, h.mpr v]
      · simp [v, mt h.mp v]
    simp only [base, ite_true, mul_one]; rw [← linear coeff ne r, card_filter]
    apply sum_congr rfl; rintro ⟨i, j, k⟩ _; exact relation ..
  · simp only [base, ite_false, mul_zero]; apply sum_eq_zero; intro w _; unfold pred
    apply ite_eq_right_iff.mpr; intro h; exfalso; apply base
    have e := ((taylor ..).symm.trans h).of_dvd (dvd_mul_left M 3)
    simpa [Nat.ModEq, Nat.add_mul_mod_self_left] using e

private def base (h : ℕ) : C :=
  (1, 1, 3 * h)

private abbrev oneC : C :=
  (1, 1, 3)

private abbrev flipC : C :=
  (3, 3, 1)

private abbrev big : C :=
  (1, 1, 27)

private def orderDigits (m : ℕ) (b : Bool) : Fin (3 * m) ≃ Fin m × Fin 3 :=
  if b then (finCongr (Nat.mul_comm 3 m)).trans finProdFinEquiv.symm
  else finProdFinEquiv.symm.trans (Equiv.prodComm ..)

private def permDigits (m : ℕ) (b c d : Bool) : Vec (3 * m) ≃ Vec m × Vec 3 :=
  ((orderDigits m b).prodCongr ((orderDigits m c).prodCongr (orderDigits m d))).trans
    { toFun := fun ((x, u), (y, v), (z, w)) => ((x, y, z), (u, v, w)),
      invFun := fun ((x, y, z), (u, v, w)) => ((x, u), (y, v), (z, w)),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

private def join (m : ℕ) (b : Bool) (u v : ℕ) : ℕ :=
  if b then v + 3 * u else u + m * v

private lemma joinVal (m : ℕ) (b : Bool) (x : Fin m) (i : Fin 3) :
    ((orderDigits m b).symm (x, i)).val = join m b x.val i.val := by cases b <;> rfl

private lemma changeDigits (c : C) (k t : ℕ) (b1 b2 b3 : Bool) :
    count c (k + 1) t =
      ∑ v : Vec (3 ^ k),
        ∑ u : Vec 3,
          if
              eval c (join (3 ^ k) b1 v.1.val u.1.val)
                  (join (3 ^ k) b2 v.2.1.val u.2.1.val)
                  (join (3 ^ k) b3 v.2.2.val u.2.2.val) ≡
                t [MOD 3 * 3 ^ k] then
            1
          else 0 := by
  let m := 3 ^ k
  let g (x : Vec (3 * m)) : ℕ :=
    if eval c x.1.val x.2.1.val x.2.2.val ≡ t [MOD 3 * m] then 1 else 0
  unfold count; rw [pow_succ']; change (∑ x : Vec (3 * m), g x) = _
  rw [← (permDigits m b1 b2 b3).symm.sum_comp g, Fintype.sum_prod_type]
  apply sum_congr rfl; rintro ⟨x, y, z⟩ _; apply sum_congr rfl; rintro ⟨i, j, k⟩ _
  dsimp [g, permDigits, Equiv.prodCongr]
  change
    (if
          eval c ((orderDigits m b1).symm (x, i)).val ((orderDigits m b2).symm (y, j)).val
              ((orderDigits m b3).symm (z, k)).val ≡
            t [MOD 3 * m] then
        1
      else 0) =
      _
  rw [joinVal, joinVal, joinVal]

private lemma peelXY (h k t : ℕ) :
    count (base h) (k + 1) (3 * t) = 3 * count (3, 3, h) k t := by
  rw [changeDigits _ _ _ true true false]; unfold count; rw [mul_sum]
  apply sum_congr rfl; rintro ⟨x, y, z⟩ _; let m := 3 ^ k
  have eq (i j w : Fin 3) :
    eval (base h) (i.val + 3 * x.val) (j.val + 3 * y.val) (z.val + m * w.val) ≡ 3 * t [MOD
        3 * m] ↔
      i = 0 ∧ j = 0 ∧ eval (3, 3, h) x.val y.val z.val ≡ t [MOD m] := by
    have v :
      eval (base h) (i.val + 3 * x.val) (j.val + 3 * y.val) (z.val + m * w.val) ≡
        i.val ^ 2 + j.val ^ 2 [MOD 3] := by
      apply Nat.modEq_iff_dvd.mpr
      refine
        ⟨-(2 * (i.val : ℤ) * x.val + 3 * x.val ^ 2 + 2 * j.val * y.val + 3 * y.val ^ 2 +
              h * (z.val + m * w.val) ^ 2),
          ?_⟩
      dsimp [eval, base]; ring
    have e0 :
      eval (base h) (0 + 3 * x.val) (0 + 3 * y.val) (z.val + m * w.val) ≡
        3 * eval (3, 3, h) x.val y.val z.val [MOD 3 * m] := by
      apply Nat.modEq_iff_dvd.mpr
      refine ⟨-(h : ℤ) * (2 * z.val * w.val + m * w.val ^ 2), ?_⟩; dsimp [eval, base]
      ring
    have zero : ∀ a b : Fin 3, (a.val ^ 2 + b.val ^ 2) % 3 = 0 → a = 0 ∧ b = 0 := by
      decide +kernel
    constructor
    · intro e
      have a :=
        v.symm.trans
          ((e.of_dvd (dvd_mul_right 3 m)).trans
            (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 3 t)))
      obtain ⟨rfl, rfl⟩ := zero i j a
      exact ⟨rfl, rfl, Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (e0.symm.trans e)⟩
    · rintro ⟨rfl, rfl, e⟩; exact e0.trans (e.mul_left' 3)
  have co :
    ∀ b : Bool,
      (∑ u : Vec 3, if u.1 = 0 ∧ u.2.1 = 0 ∧ b = true then 1 else 0) =
        3 * (if b then 1 else 0) :=
    by decide +kernel
  calc
    _ =
        (∑ u : Vec 3,
          if
              u.1 = 0 ∧
                u.2.1 = 0 ∧
                  decide (eval (3, 3, h) x.val y.val z.val ≡ t [MOD m]) = true then
            1
          else 0) := by
      apply sum_congr rfl; rintro ⟨i, j, w⟩ _; simp only [decide_eq_true_eq]
      apply ite_congr (propext (eq i j w)) <;> intro _ <;> rfl
    _ = _ := by
      simpa only [decide_eq_true_eq] using
        co (decide (eval (3, 3, h) x.val y.val z.val ≡ t [MOD m]))

private lemma peelZ (k t : ℕ) : count flipC (k + 1) (3 * t) = 9 * count oneC k t := by
  rw [changeDigits _ _ _ false false true]; unfold count; rw [mul_sum]
  apply sum_congr rfl; rintro ⟨x, y, z⟩ _; let m := 3 ^ k
  have eq (i j w : Fin 3) :
    eval flipC (x.val + m * i.val) (y.val + m * j.val) (w.val + 3 * z.val) ≡ 3 * t [MOD
        3 * m] ↔
      w = 0 ∧ eval oneC x.val y.val z.val ≡ t [MOD m] := by
    have v :
      eval flipC (x.val + m * i.val) (y.val + m * j.val) (w.val + 3 * z.val) ≡
        w.val ^ 2 [MOD 3] := by
      apply Nat.modEq_iff_dvd.mpr
      refine
        ⟨-((x.val + (m : ℤ) * i.val) ^ 2 + (y.val + m * j.val) ^ 2 + 2 * w.val * z.val +
              3 * z.val ^ 2),
          ?_⟩
      dsimp [eval]; ring
    have e0 :
      eval flipC (x.val + m * i.val) (y.val + m * j.val) (0 + 3 * z.val) ≡
        3 * eval oneC x.val y.val z.val [MOD 3 * m] := by
      apply Nat.modEq_iff_dvd.mpr
      refine
        ⟨-(2 * (x.val : ℤ) * i.val + m * i.val ^ 2 + 2 * y.val * j.val + m * j.val ^ 2),
          ?_⟩
      dsimp [eval]; ring
    constructor
    · intro e
      have a :=
        v.symm.trans
          ((e.of_dvd (dvd_mul_right 3 m)).trans
            (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 3 t)))
      obtain rfl : w = 0 := (by decide : ∀ w : Fin 3, w.val ^ 2 % 3 = 0 → w = 0) w a
      exact ⟨rfl, Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (e0.symm.trans e)⟩
    · rintro ⟨rfl, e⟩; exact e0.trans (e.mul_left' 3)
  have co :
    ∀ b : Bool,
      (∑ u : Vec 3, if u.2.2 = 0 ∧ b = true then 1 else 0) = 9 * (if b then 1 else 0) :=
    by decide +kernel
  calc
    _ =
        (∑ u : Vec 3,
          if u.2.2 = 0 ∧ decide (eval oneC x.val y.val z.val ≡ t [MOD m]) = true then 1
          else 0) := by
      apply sum_congr rfl; rintro ⟨i, j, w⟩ _; simp only [decide_eq_true_eq]
      apply ite_congr (propext (eq i j w)) <;> intro _ <;> rfl
    _ = _ := by
      simpa only [decide_eq_true_eq] using
        co (decide (eval oneC x.val y.val z.val ≡ t [MOD m]))

private lemma peelAll (k t : ℕ) : count (3, 3, 9) (k + 1) (3 * t) = 27 * count oneC k t := by
  rw [changeDigits _ _ _ false false false]; unfold count; rw [mul_sum]
  apply sum_congr rfl; rintro ⟨x, y, z⟩ _; let m := 3 ^ k
  have eq (i j w : Fin 3) :
    eval (3, 3, 9) (x.val + m * i.val) (y.val + m * j.val) (z.val + m * w.val) ≡
        3 * t [MOD 3 * m] ↔
      eval oneC x.val y.val z.val ≡ t [MOD m] := by
    have d :
      eval (3, 3, 9) (x.val + m * i.val) (y.val + m * j.val) (z.val + m * w.val) ≡
        3 * eval oneC x.val y.val z.val [MOD 3 * m] := by
      apply Nat.modEq_iff_dvd.mpr
      refine
        ⟨-(2 * (x.val : ℤ) * i.val + m * i.val ^ 2 + 2 * y.val * j.val + m * j.val ^ 2 +
              3 * (2 * z.val * w.val + m * w.val ^ 2)),
          ?_⟩
      dsimp [eval]; ring
    exact
      ⟨fun e => Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (d.symm.trans e), fun e =>
        d.trans (e.mul_left' 3)⟩
  calc
    _ = (∑ _ : Vec 3, if eval oneC x.val y.val z.val ≡ t [MOD m] then 1 else 0) := by
      apply sum_congr rfl; rintro ⟨i, j, w⟩ _
      exact ite_congr (propext (eq i j w)) (fun _ => rfl) (fun _ => rfl)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]; rfl

private lemma congrT (c : C) (k : ℕ) {t u : ℕ} (e : t ≡ u [MOD 3 ^ k]) :
    count c k t = count c k u := by
  unfold count; apply sum_congr rfl; intro v _
  apply ite_congr (propext ⟨fun a => a.trans e, fun a => a.trans e.symm⟩) <;> intro _ <;>
    rfl

private lemma initial (c : C) (k t : ℕ) (h : ¬3 ∣ t) :
    count c (k + 1) t = 9 ^ k * count c 1 (t % 3) := by
  induction k with
  | zero => rw [pow_zero, one_mul]; exact congrT c 1 (Nat.mod_modEq t 3).symm
  | succ k ih => rw [lift c (k + 1) t (by omega) h, ih, pow_succ]; ring

private lemma values :
    (∀ i : Fin 3, count big 1 i.val = ![3, 12, 12] i) ∧
      (∀ i : Fin 3, count oneC 1 i.val = ![3, 12, 12] i) ∧
        (∀ i : Fin 3, count flipC 1 i.val = ![9, 18, 0] i) ∧
          (∀ i : Fin 3, count (3, 3, 9) 1 i.val = ![27, 0, 0] i) :=
  by decide +kernel

private lemma nondiv (c : C) (k u : ℕ) (hu : ¬3 ∣ u) (t₁ t₂ : ℕ) (h1 : count c 1 1 = t₁)
    (h2 : count c 1 2 = t₂) :
    count c (k + 1) u = 9 ^ k * (if u % 3 = 1 then t₁ else t₂) := by
  rw [initial c k u hu]; have e : u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases e with a | a <;> simp [a, h1, h2]

private lemma everyOther (s k t : ℕ) :
    count oneC (2 * s + k) (3 ^ (2 * s) * t) = 27 ^ s * count oneC k t := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2 * (s + 1) + k = 2 * s + k + 1 + 1 by omega,
      show 3 ^ (2 * (s + 1)) * t = 3 * (3 * (3 ^ (2 * s) * t)) by
        rw [show 2 * (s + 1) = 2 * s + 2 by
    omega, pow_add]; ring]
    change count (base 1) _ _ = _; rw [peelXY]; change 3 * count flipC _ _ = _
    rw [peelZ, ih, pow_succ]; ring

private lemma sep2 (k m : ℕ) : count big (k + 2) (9 * m) = 81 * count oneC k m := by
  change count (base 9) _ _ = _; rw [show 9 * m = 3 * (3 * m) by
  ring, peelXY, peelAll]
  ring

private lemma vOne (k u : ℕ) (h : ¬3 ∣ u) : count big (k + 2) (3 * u) = 0 := by
  change count (base 9) _ _ = _
  rw [peelXY, nondiv (3, 3, 9) k u h 0 0 (values.2.2.2 1) (values.2.2.2 2)]; simp

private lemma evenVal (s k u : ℕ) (h : ¬3 ∣ u) :
    count big (2 * s + k + 1) (3 ^ (2 * s) * u) =
      4 * 3 ^ (2 * (2 * s + k + 1) - 1 - (s - 1)) := by
  cases s with
  | zero =>
    simp only [mul_zero, zero_add, pow_zero, one_mul, Nat.zero_sub, Nat.sub_zero]
    rw [nondiv big k u h 12 12 (values.1 1) (values.1 2)]; simp only [ite_self]
    rw [show 9 ^ k = 3 ^ (2 * k) by rw [pow_mul]; rfl,
      show 2 * (k + 1) - 1 = 2 * k + 1 by
    omega, pow_succ]
    ring
  | succ s =>
    rw [show 2 * (s + 1) + k + 1 = (2 * s + (k + 1)) + 2 by omega,
      show 3 ^ (2 * (s + 1)) * u = 9 * (3 ^ (2 * s) * u) by
        rw [show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]; ring,
      sep2, everyOther, nondiv oneC k u h 12 12 (values.2.1 1) (values.2.1 2)]
    simp only [ite_self]
    rw [show 27 ^ s = 3 ^ (3 * s) by rw [pow_mul]; rfl,
      show 9 ^ k = 3 ^ (2 * k) by rw [pow_mul]; rfl,
      show 2 * (2 * s + (k + 1) + 2) - 1 - (s + 1 - 1) = 3 * s + 2 * k + 5 by omega,
      pow_add, pow_add]
    ring

private lemma oddVal (s k u : ℕ) (h : ¬3 ∣ u) :
    count big (2 * s + 3 + k + 1) (3 ^ (2 * s + 3) * u) =
      (if u % 3 = 1 then 2 * 3 ^ (2 * (2 * s + 3 + k + 1) - 1 - s) else 0) := by
  rw [show 2 * s + 3 + k + 1 = (2 * s + (k + 1 + 1)) + 2 by omega,
    show 3 ^ (2 * s + 3) * u = 9 * (3 ^ (2 * s) * (3 * u)) by rw [pow_add]; ring, sep2,
    everyOther]
  change 81 * (27 ^ s * count (base 1) _ _) = _
  rw [peelXY, nondiv flipC k u h 18 0 (values.2.2.1 1) (values.2.2.1 2)]; split_ifs
  · rw [show 27 ^ s = 3 ^ (3 * s) by rw [pow_mul]; rfl,
      show 9 ^ k = 3 ^ (2 * k) by rw [pow_mul]; rfl,
      show 2 * (2 * s + (k + 1 + 1) + 2) - 1 - s = 3 * s + 2 * k + 7 by omega, pow_add,
      pow_add]
    ring
  · ring

private lemma zeroVal (k : ℕ) : count big k 0 = 3 ^ (2 * (k / 2) + k - ((k - 2) / 2)) := by
  rcases k with _ | (_ | k)
  · decide
  · decide
  · rw [show count big (k + 2) 0 = count big (k + 2) (9 * 0) by
    rfl, sep2]
    let r := k % 2; let s := k / 2; have e : k = 2 * s + r := by dsimp [s, r]; omega
    have j : count oneC k 0 = 27 ^ s * count oneC r 0 := by
      simpa only [mul_zero, ← e] using everyOther s r 0
    rw [j, show 27 ^ s = 3 ^ (3 * s) by
    rw [pow_mul]; rfl]
    have v : r = 0 ∨ r = 1 := by dsimp [r]; omega
    rcases v with v | v
    · rw [v, show count oneC 0 0 = 1 by decide,
        show 2 * ((k + 2) / 2) + (k + 2) - (k + 2 - 2) / 2 = 3 * s + 4 by
          dsimp [r, s] at *; omega, pow_add]; ring
    · rw [v, show count oneC 1 0 = 3 by decide,
        show 2 * ((k + 2) / 2) + (k + 2) - (k + 2 - 2) / 2 = 3 * s + 5 by
          dsimp [r, s] at *; omega, pow_add]; ring

private lemma normalizedEven (s j u : ℕ) (h : ¬3 ∣ u) :
    let k := 2 * s + j + 1
    (count big k (3 ^ (2 * s) * u) : ℚ) / 3 ^ (2 * k) = 4 / (3 ^ (1 + (s - 1))) := by
  intro k; rw [evenVal _ _ _ h]; push_cast
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [mul_assoc, ← pow_add,
    show 2 * (2 * s + j + 1) - 1 - (s - 1) + (1 + (s - 1)) = 2 * k by dsimp [k]; omega]

private lemma normalizedOdd (s j u : ℕ) (h : ¬3 ∣ u) :
    let k := 2 * s + 3 + j + 1
    (count big k (3 ^ (2 * s + 3) * u) : ℚ) / 3 ^ (2 * k) =
      (if u % 3 = 1 then 2 / (3 ^ (1 + s)) else 0) := by
  intro k; rw [oddVal _ _ _ h]; split_ifs
  · push_cast; apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [mul_assoc, ← pow_add,
      show 2 * (2 * s + 3 + j + 1) - 1 - s + (1 + s) = 2 * k by dsimp [k]; omega]
  · simp

/-- **Three-adic densities for a ternary form of determinant twenty-seven.**
For $Q=x^2+y^2+27z^2$ let $N_k(m)$ count ordered solutions modulo $3^k$.
For a nonzero residue write $m=3^v u$ with $3\nmid u$ and $v<k$. If $v=2s$,
then $N_k(m)=4\cdot3^{2k-1-\max(0,s-1)}$. At $v=1$ the count is zero.
If $v=2s+3$ it is $2\cdot3^{2k-1-s}$ for $u=1\pmod3$ and zero otherwise.
The three-adic density is the count divided by $3^{2k}$, already constant
for $k>v$. For the zero residue the count is
$3^{2\lfloor k/2\rfloor+k-\max(0,\lceil(k-3)/2\rceil)}$.

The unit norm $x^2+y^2$ has four representations of each nonzero residue
modulo three, and can vanish there only when both coordinates vanish.
Removing the forced factors of three reduces the problem to
$x^2+y^2+3z^2$ and $3x^2+3y^2+z^2$. At modulus $729$ the counts for
$m=0,1,3,9,27,54,81,243$ are $59049,708588,0,708588,354294,0,236196,118098$.

Source: J. Hanke, [Quadratic Forms and Automorphic Forms](https://swc-math.github.io/aws/2009/09HankeNotes.pdf#page=37),
Theorem 1.8.2, p. 19, and Lemma 2.7.2, pp. 37–38. The normalization
comes from the notes. The singular fibers of this form are derived here. -/
public theorem three_adic_densities_of_the_ternary_form_with_coefficient_twenty_seven :
    let N (k t : ℕ) : ℕ :=
      ∑ v : Fin (3 ^ k) × Fin (3 ^ k) × Fin (3 ^ k),
        if v.1.val ^ 2 + v.2.1.val ^ 2 + 27 * v.2.2.val ^ 2 ≡ t [MOD 3 ^ k] then 1 else 0
    (∀ k : ℕ, N k 0 = 3 ^ (2 * (k / 2) + k - ((k - 2) / 2))) ∧
      (∀ k u : ℕ, ¬3 ∣ u → N (k + 2) (3 * u) = 0) ∧
        (∀ s j u : ℕ,
            ¬3 ∣ u →
              let k := 2 * s + j + 1
              N k (3 ^ (2 * s) * u) = 4 * 3 ^ (2 * k - 1 - (s - 1)) ∧
                (N k (3 ^ (2 * s) * u) : ℚ) / 3 ^ (2 * k) = 4 / (3 ^ (1 + (s - 1)))) ∧
          (∀ s j u : ℕ,
              ¬3 ∣ u →
                let k := 2 * s + 3 + j + 1
                N k (3 ^ (2 * s + 3) * u) =
                    (if u % 3 = 1 then 2 * 3 ^ (2 * k - 1 - s) else 0) ∧
                  (N k (3 ^ (2 * s + 3) * u) : ℚ) / 3 ^ (2 * k) =
                    (if u % 3 = 1 then 2 / (3 ^ (1 + s)) else 0)) ∧
            (∀ i : Fin 8,
              N 6 (![0, 1, 3, 9, 27, 54, 81, 243] i) =
                ![59049, 708588, 0, 708588, 354294, 0, 236196, 118098] i) := by
  intro N
  have eq (k t : ℕ) : N k t = count big k t := by dsimp [N, count, big, eval]; simp
  simp only [eq]
  refine
    ⟨zeroVal, vOne, fun s j u h => ⟨evenVal s j u h, normalizedEven s j u h⟩,
      fun s j u h => ⟨oddVal s j u h, normalizedOdd s j u h⟩, ?_⟩
  intro i; fin_cases i
  · exact zeroVal 6
  · exact evenVal 0 5 1 (by decide)
  · exact vOne 4 1 (by decide)
  · exact evenVal 1 3 1 (by decide)
  · exact oddVal 0 2 1 (by decide)
  · exact oddVal 0 2 2 (by decide)
  · exact evenVal 2 1 1 (by decide)
  · exact oddVal 1 0 1 (by decide)


end TernaryThreeDensity
