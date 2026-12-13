/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Two sigma sums modulo the cube of the eighth cyclotomic polynomial -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def h {A : Type} [_i : CommRing A] (x : A) : A :=
  x ^ 4 + 1

private def iv {A : Type} [_i : CommRing A] (x : A) : A :=
  -x ^ 11 - 3 * x ^ 7 - 3 * x ^ 3

private def answer {A : Type} [_i : CommRing A] (x : A) : A :=
  (-6 - 4 * x - 2 * x ^ 2 - 6 * x ^ 3) + (-66 - 38 * x - 14 * x ^ 2 - 60 * x ^ 3) * h x +
    (-1310 - 752 * x - 268 * x ^ 2 - 1156 * x ^ 3) * (h x) ^ 2

private def p {A : Type} [_i : CommRing A] (x : A) (n : ℕ) : A :=
  ∏ j ∈ range n, (1 - x ^ (j + 1))

private def L {A : Type} [_i : CommRing A] (x : A) (n : ℕ) : A :=
  1 + ∑ j ∈ range n, (-1) ^ j * x ^ (j + 1) * p x j

private def R {A : Type} [_i : CommRing A] (v : A) (n : ℕ) : A :=
  ∑ j ∈ range n, 2 * v ^ (j + 1) * p (v ^ 2) j

private noncomputable def H : Polynomial ℤ :=
  (Polynomial.X ^ 4 + 1) ^ 3

private abbrev A :=
  AdjoinRoot H

private noncomputable def q : A :=
  AdjoinRoot.root H

private theorem annih : (q ^ 4 + 1) ^ 3 = 0 := by
  have t := AdjoinRoot.mk_self (f := H)
  change AdjoinRoot.mk H ((Polynomial.X ^ 4 + 1) ^ 3) = 0 at t;
  simpa [q, AdjoinRoot.mk_X] using t

private theorem invQ : q * iv q = 1 := by unfold iv; linear_combination -annih

private abbrev V :=
  Fin 12 → ℤ

private def oneV : V := fun i ↦ if i = 0 then 1 else 0

private noncomputable def ev (v : V) : A :=
  ∑ i : Fin 12, (v i : A) * q ^ i.val

private def up (v : V) : V :=
  ![0 - v 11, v 0, v 1, v 2, v 3 - 3 * v 11, v 4, v 5, v 6, v 7 - 3 * v 11, v 8, v 9, v 10]

private def down (v : V) : V :=
  ![v 1, v 2, v 3, v 4 - 3 * v 0, v 5, v 6, v 7, v 8 - 3 * v 0, v 9, v 10, v 11, 0 - v 0]

private theorem shiftUp (v : V) : ev (up v) = q * ev v := by
  simp [ev, up, Fin.sum_univ_succ]
  linear_combination -(v 11 : A) * annih

private theorem shiftDown (v : V) : ev (down v) = iv q * ev v := by
  have hu : up (down v) = v := by funext i; fin_cases i <;> simp [up, down]
  have e := shiftUp (down v); rw [hu] at e;
  rw [e, ← mul_assoc, mul_comm (iv q) q, invQ, one_mul]

private theorem oneEv : ev oneV = 1 := by simp [ev, oneV, ite_mul]

private theorem subEv (a b : V) : ev (a - b) = ev a - ev b := by
  unfold ev
  simp [sub_mul, sum_sub_distrib]

private theorem addEv (a b : V) : ev (a + b) = ev a + ev b := by
  unfold ev
  simp [add_mul, sum_add_distrib]

private theorem scEv (a : ℤ) (v : V) : ev (fun i ↦ a * v i) = (a : A) * ev v := by
  unfold ev
  rw [mul_sum]; simp [mul_assoc]

private theorem iterEv (step : V → V) (x : A) (hh : ∀ v, ev (step v) = x * ev v) (n : ℕ)
    (v : V) : ev (step^[n] v) = x ^ n * ev v := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', hh, ih, pow_succ]; ring

private def prodV (step : V → V) (d : ℕ) : ℕ → V
  | 0 => oneV
  | n + 1 =>
    let u := prodV step d n;
    u - step^[d * (n + 1)] u

private theorem prodEv (step : V → V) (x : A) (hh : ∀ v, ev (step v) = x * ev v) (d n : ℕ) :
    ev (prodV step d n) = p (x ^ d) n := by
  induction n with
  | zero => simp [prodV, p, oneEv]
  | succ n ih =>
    rw [prodV, subEv, iterEv step x hh, ih]; unfold p
    rw [prod_range_succ, ← pow_mul]; ring

private def sumV (step : V → V) (d : ℕ) (w : ℕ → ℤ) (init : V) : ℕ → V
  | 0 => init
  | n + 1 => sumV step d w init n + (fun i ↦ w n * (step^[n + 1] (prodV step d n)) i)

private theorem sumEv (step : V → V) (x : A) (hh : ∀ v, ev (step v) = x * ev v) (d : ℕ)
    (w : ℕ → ℤ) (init : V) (n : ℕ) :
    ev (sumV step d w init n) =
      ev init + ∑ j ∈ range n, (w j : A) * x ^ (j + 1) * p (x ^ d) j := by
  induction n with
  | zero => simp [sumV]
  | succ n ih =>
    rw [sumV, addEv, scEv, iterEv step x hh, prodEv step x hh, ih, sum_range_succ]; ring

private def Vleft :=
  sumV up 1 (fun n ↦ (-1) ^ n) oneV

private def Vright :=
  sumV down 2 (fun _ ↦ 2) 0

private theorem leftEv (n : ℕ) : ev (Vleft n) = L q n := by
  rw [Vleft, sumEv up q shiftUp]
  simp [oneEv, L]

private theorem rightEv (n : ℕ) : ev (Vright n) = R (iv q) n := by
  rw [Vright, sumEv down (iv q) shiftDown]; simp [ev, R]

private def coeffV : V :=
  ![-1382, -794, -284, -1222, -2686, -1542, -550, -2372, -1310, -752, -268, -1156]

private theorem targetEv : ev coeffV = answer q := by
  simp [ev, coeffV, answer, h, Fin.sum_univ_succ]; ring

private theorem evInj : Function.Injective ev := by
  intro a b eq; let v := a - b;
  let f : Polynomial ℤ := ∑ i : Fin 12, Polynomial.C (v i) * Polynomial.X ^ i.val
  have hh : (AdjoinRoot.mk H) f = 0 := by
    have z : ev v = 0 := by rw [show ev v = ev a - ev b from subEv _ _, eq, sub_self]
    rw [← z]; unfold f ev;
    simp only [map_sum, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C];
    apply sum_congr rfl; intro i _;
    change (AdjoinRoot.of H) (v i) * q ^ i.val = (v i : A) * q ^ i.val;
    simpa only [Int.cast_id] using
      congrArg (fun x : A ↦ x * q ^ i.val) (map_intCast (AdjoinRoot.of H) (v i))
  have mon : (Polynomial.X ^ 4 + 1 : Polynomial ℤ).Monic :=
    Polynomial.monic_X_pow_add (by simp)
  have dg : H.degree = 12 := by
    unfold H
    rw [Polynomial.degree_pow, Polynomial.degree_add_eq_left_of_degree_lt (by simp)]; norm_num
  have f0 : f = 0 := by
    by_contra ne
    apply AdjoinRoot.mk_ne_zero_of_degree_lt (mon.pow 3) ne _ hh; change f.degree < H.degree;
    rw [dg]; exact Polynomial.degree_sum_fin_lt v
  funext i; have e := congrArg (fun f : Polynomial ℤ ↦ f.coeff i.val) f0;
  have zz : v i = 0 := by simpa [f, Fin.val_eq_val] using e
  exact sub_eq_zero.mp zz

private def leftProd : Fin 25 → V :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, -1, -1, 0, 1, 1, -1, 0, 0, 0, 0, 0],
    ![1, -1, -1, 0, 0, 2, 0, 0, -1, -1, 1, 0], ![1, -2, -2, 1, 0, -2, -2, 4, -1, -4, -4, 3],
    ![11, -7, -3, -3, 26, -14, -6, -6, 19, -11, -7, -7],
    ![30, 8, 12, 16, 72, 24, 32, 40, 50, 16, 20, 24],
    ![-48, -16, -16, -16, -112, -32, -32, -32, -64, -16, -16, -16],
    ![-64, 64, 0, 0, -144, 144, 0, 0, -80, 80, 0, 0],
    ![-64, 64, 96, -96, -144, 144, 208, -208, -80, 80, 112, -112],
    ![48, 208, -48, 0, 96, 448, -96, 0, 48, 240, -48, 0],
    ![96, 512, -96, 0, 192, 1088, -192, 0, 96, 576, -96, 0],
    ![96, 608, 608, -96, 192, 1280, 1280, -192, 96, 672, 672, -96],
    ![-768, 704, 704, 704, -1600, 1472, 1472, 1472, -832, 768, 768, 768],
    ![-1728, -256, -256, -256, -3584, -512, -512, -512, -1856, -256, -256, -256],
    ![512, 0, 0, 0, 1024, 0, 0, 0, 512, 0, 0, 0],
    ![512, -512, 0, 0, 1024, -1024, 0, 0, 512, -512, 0, 0],
    ![512, -512, -512, 512, 1024, -1024, -1024, 1024, 512, -512, -512, 512],
    ![0, -1024, 0, 0, 0, -2048, 0, 0, 0, -1024, 0, 0],
    ![0, -2048, 0, 0, 0, -4096, 0, 0, 0, -2048, 0, 0],
    ![0, -2048, -2048, 0, 0, -4096, -4096, 0, 0, -2048, -2048, 0],
    ![2048, -2048, -2048, -2048, 4096, -4096, -4096, -4096, 2048, -2048, -2048, -2048],
    ![4096, 0, 0, 0, 8192, 0, 0, 0, 4096, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def leftSum : Fin 25 → V :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, -1, 2, -1, -1, 1, 0, 0, 0, 0, 0],
    ![1, 1, -1, 2, -2, 0, 2, 0, -1, -1, 1, 0], ![1, 2, 0, 1, -2, 4, 4, -4, -1, 2, 6, -3],
    ![11, -3, -1, -3, 24, -8, 0, -14, 19, -5, 3, -13],
    ![-8, -18, -16, -22, -22, -46, -38, -60, -12, -32, -24, -44],
    ![-86, -42, -44, -54, -206, -102, -102, -132, -126, -64, -60, -84],
    ![-70, -122, -60, -70, -174, -278, -134, -164, -110, -160, -76, -100],
    ![-70, -122, 36, -166, -174, -278, 74, -372, -110, -160, 36, -212],
    ![-182, -266, 180, -262, -414, -582, 378, -580, -238, -320, 196, -324],
    ![-134, 38, 132, -262, -318, 58, 282, -580, -190, 16, 148, -324],
    ![-134, -58, -572, -166, -318, -134, -1190, -388, -190, -80, -620, -228],
    ![-998, 38, -476, 634, -2110, 58, -998, 1276, -1118, 16, -524, 636],
    ![-38, 998, 484, 1594, -126, 2042, 986, 3260, -94, 1040, 500, 1660],
    ![2202, 1254, 740, 1850, 4482, 2554, 1498, 3772, 2274, 1296, 756, 1916],
    ![2202, 1766, 740, 1850, 4482, 3578, 1498, 3772, 2274, 1808, 756, 1916],
    ![2202, 1766, 228, 2362, 4482, 3578, 474, 4796, 2274, 1808, 244, 2428],
    ![2714, 2278, -284, 2874, 5506, 4602, -550, 5820, 2786, 2320, -268, 2940],
    ![2714, 1254, -284, 2874, 5506, 2554, -550, 5820, 2786, 1296, -268, 2940],
    ![2714, 1254, 1764, 2874, 5506, 2554, 3546, 5820, 2786, 1296, 1780, 2940],
    ![4762, 1254, 1764, 826, 9602, 2554, 3546, 1724, 4834, 1296, 1780, 892],
    ![2714, -794, -284, -1222, 5506, -1542, -550, -2372, 2786, -752, -268, -1156],
    ![-1382, -794, -284, -1222, -2686, -1542, -550, -2372, -1310, -752, -268, -1156]]

private def rightProd : Fin 13 → V :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 3, 0, 0, 0, 3, 0, 0, 0, 1, 0],
    ![4, 0, 9, 0, 3, 0, 11, 0, 1, 0, 4, 0], ![20, 0, -7, 0, 26, 0, -12, 0, 10, 0, -5, 0],
    ![-32, 0, 4, 0, -56, 0, 8, 0, -24, 0, 4, 0],
    ![-36, 0, -52, 0, -64, 0, -96, 0, -28, 0, -44, 0],
    ![-96, 0, -128, 0, -176, 0, -240, 0, -80, 0, -112, 0],
    ![-272, 0, 32, 0, -512, 0, 64, 0, -240, 0, 32, 0],
    ![128, 0, 0, 0, 256, 0, 0, 0, 128, 0, 0, 0],
    ![128, 0, 128, 0, 256, 0, 256, 0, 128, 0, 128, 0],
    ![256, 0, 256, 0, 512, 0, 512, 0, 256, 0, 256, 0],
    ![512, 0, 0, 0, 1024, 0, 0, 0, 512, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def rightSum : Fin 13 → V :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -6, 0, 0, 0, -6, 0, 0, 0, -2],
    ![6, 0, -6, -6, 6, 0, -6, -6, 2, 0, -2, -2],
    ![6, -18, -6, -38, 6, -22, -6, -52, 2, -8, -2, -20],
    ![-62, -18, 12, -38, -94, -22, 26, -52, -38, -8, 12, -20],
    ![-62, -26, 12, -134, -94, -38, 26, -228, -38, -16, 12, -100],
    ![58, -26, -92, -134, 130, -38, -166, -228, 66, -16, -76, -100],
    ![58, -282, -92, -454, 130, -518, -166, -836, 66, -240, -76, -388],
    ![-614, -282, -28, -454, -1150, -518, -38, -836, -542, -240, -12, -388],
    ![-614, -282, -28, -710, -1150, -518, -38, -1348, -542, -240, -12, -644],
    ![-358, -282, -284, -710, -638, -518, -550, -1348, -286, -240, -268, -644],
    ![-358, -794, -284, -1222, -638, -1542, -550, -2372, -286, -752, -268, -1156],
    ![-1382, -794, -284, -1222, -2686, -1542, -550, -2372, -1310, -752, -268, -1156]]

private def fast {n : ℕ} (v : Fin n → ℤ) :=
  Array.ofFn v

private def applyV (step : V → V) : ℕ → V → Array ℤ
  | 0, v => fast v
  | k + 1, v =>
    let a := applyV step k v;
    fast (step (fun i ↦ a[i.val]!))

private theorem applyV_ok (s : V → V) (n : ℕ) (v : V) (i : Fin 12) :
    (applyV s n v)[i.val]! = (s^[n] v) i := by
  induction n generalizing i with
  | zero => simp [applyV, fast]
  | succ n ih => rw [applyV, Function.iterate_succ_apply']; simp [fast, ih]

private theorem leftData (i : Fin 25) :
    prodV up 1 i.val = leftProd i ∧ Vleft i.val = leftSum i := by
  have eq :
    ∀ j : Fin 24,
      ∀ l : Fin 12,
        leftProd j.succ l =
            leftProd j.castSucc l -
              (applyV up (1 * (j.val + 1)) (leftProd j.castSucc))[l.val]! ∧
          leftSum j.succ l =
            leftSum j.castSucc l +
              (fun k : ℕ ↦ (-1 : ℤ) ^ k) j.val *
                (applyV up (j.val + 1) (leftProd j.castSucc))[l.val]! :=
    by decide +kernel
  refine Fin.induction ?_ ?_ i
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · intro j ih; obtain ⟨p, s⟩ := ih;
    change
      prodV up 1 (j.val + 1) = _ ∧ sumV up 1 (fun k : ℕ ↦ (-1 : ℤ) ^ k) oneV (j.val + 1) = _;
    rw [prodV, sumV]; change sumV up 1 (fun k : ℕ ↦ (-1 : ℤ) ^ k) oneV j.val = _ at s;
    simp only [Fin.val_castSucc] at p; rw [p, s]; constructor <;> funext l
    · simpa only [Pi.sub_apply, applyV_ok] using (eq j l).1.symm
    · simpa only [Pi.add_apply, applyV_ok] using (eq j l).2.symm

private theorem rightData (i : Fin 13) :
    prodV down 2 i.val = rightProd i ∧ Vright i.val = rightSum i := by
  have eq :
    ∀ j : Fin 12,
      ∀ l : Fin 12,
        rightProd j.succ l =
            rightProd j.castSucc l -
              (applyV down (2 * (j.val + 1)) (rightProd j.castSucc))[l.val]! ∧
          rightSum j.succ l =
            rightSum j.castSucc l +
              (fun _ : ℕ ↦ (2 : ℤ)) j.val *
                (applyV down (j.val + 1) (rightProd j.castSucc))[l.val]! :=
    by decide +kernel
  refine Fin.induction ?_ ?_ i
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · intro j ih; obtain ⟨p, s⟩ := ih;
    change prodV down 2 (j.val + 1) = _ ∧ sumV down 2 (fun _ : ℕ ↦ (2 : ℤ)) 0 (j.val + 1) = _;
    rw [prodV, sumV]; change sumV down 2 (fun _ : ℕ ↦ (2 : ℤ)) 0 j.val = _ at s;
    simp only [Fin.val_castSucc] at p; rw [p, s]; constructor <;> funext l
    · simpa only [Pi.sub_apply, applyV_ok] using (eq j l).1.symm
    · simpa only [Pi.add_apply, applyV_ok] using (eq j l).2.symm

private theorem prodTail {B : Type} [CommRing B] (x : B) (m n : ℕ) (hz : p x m = 0)
    (hm : m ≤ n) : p x n = 0 := by
  induction n, hm using Nat.le_induction with
  | base => exact hz
  | succ k _ ih => rw [p, prod_range_succ]; change p x k * _ = 0; rw [ih, zero_mul]

private theorem ends : p q 24 = 0 ∧ p ((iv q) ^ 2) 12 = 0 := by
  have l := prodEv up q shiftUp 1 24; have r := prodEv down (iv q) shiftDown 2 12;
  rw [pow_one] at l; have ll : prodV up 1 24 = leftProd 24 := (leftData 24).1;
  have rr : prodV down 2 12 = rightProd 12 := (rightData 12).1; rw [← l, ← r, ll, rr];
  have hl : leftProd 24 = 0 := by decide +kernel
  have hr : rightProd 12 = 0 := by decide +kernel
  rw [hl, hr]; simp [ev]

private theorem equalL (n : ℕ) : L q n = answer q ↔ 24 ≤ n := by
  by_cases hn : 24 ≤ n
  · simp only [hn, iff_true];
    induction n, hn using Nat.le_induction with
    | base =>
      rw [← leftEv, ← targetEv]
      exact congrArg ev ((leftData 24).2.trans (by decide +kernel))
    | succ k h ih =>
      rw [L, sum_range_succ, prodTail _ _ _ ends.1 h, mul_zero, add_zero]
      exact ih
  · simp only [hn, iff_false]; intro h; let i : Fin 24 := ⟨n, by omega⟩;
    have e := evInj ((leftEv n).trans (h.trans targetEv.symm));
    have hi : Vleft n = leftSum i.castSucc := (leftData i.castSucc).2; rw [hi] at e;
    exact (by decide +kernel : ∀ i : Fin 24, leftSum i.castSucc ≠ coeffV) i e

private theorem equalR (n : ℕ) : R (iv q) n = answer q ↔ 12 ≤ n := by
  by_cases hn : 12 ≤ n
  · simp only [hn, iff_true];
    induction n, hn using Nat.le_induction with
    | base =>
      rw [← rightEv, ← targetEv]
      exact congrArg ev ((rightData 12).2.trans (by decide +kernel))
    | succ k h ih =>
      rw [R, sum_range_succ, prodTail _ _ _ ends.2 h, mul_zero, add_zero]
      exact ih
  · simp only [hn, iff_false]; intro h; let i : Fin 12 := ⟨n, by omega⟩;
    have e := evInj ((rightEv n).trans (h.trans targetEv.symm));
    have hi : Vright n = rightSum i.castSucc := (rightData i.castSucc).2; rw [hi] at e;
    exact (by decide +kernel : ∀ i : Fin 12, rightSum i.castSucc ≠ coeffV) i e

/-- **Two sigma sums modulo the cube of the eighth cyclotomic polynomial**

Let $H=X^4+1$ and let $q$ denote $X$ in $\mathbb Z[X]/(H^3)$. Set
$L_N=1+\sum_{n<N}(-1)^n q^{n+1}\prod_{j=1}^n(1-q^j)$ and
$R_N=2\sum_{n<N}q^{-(n+1)}\prod_{j=1}^n(1-q^{-2j})$. Their common terminal value is
$A+BH+CH^2$, with $A=-6-4q-2q^2-6q^3$, $B=-66-38q-14q^2-60q^3$, and
$C=-1310-752q-268q^2-1156q^3$. The left sum attains it exactly when $N\ge24$;
the right sum does so exactly when $N\ge12$. Here $q^{-1}=-q^{11}-3q^7-3q^3$.

Source: Don Zagier, [Quantum modular forms](https://people.mpim-bonn.mpg.de/zagier/files/qmf/fulltext.pdf#page=5),
Example 1, p. 5, equations (8)–(9) and the expansion at roots of unity discussed
after (11). The residue modulo $H^3$ and the sharp cutoffs are derived here. -/
public theorem two_sigma_sums_modulo_the_cube_of_the_eighth_cyclotomic_polynomial :
    let h {A : Type} [_i : CommRing A] (x : A) : A := x ^ 4 + 1
    let iv {A : Type} [_i : CommRing A] (x : A) : A := -x ^ 11 - 3 * x ^ 7 - 3 * x ^ 3
    let answer {A : Type} [_i : CommRing A] (x : A) : A :=
      (-6 - 4 * x - 2 * x ^ 2 - 6 * x ^ 3) + (-66 - 38 * x - 14 * x ^ 2 - 60 * x ^ 3) * h x +
        (-1310 - 752 * x - 268 * x ^ 2 - 1156 * x ^ 3) * (h x) ^ 2
    let p {A : Type} [_i : CommRing A] (x : A) (n : ℕ) : A := ∏ j ∈ range n, (1 - x ^ (j + 1))
    let L {A : Type} [_i : CommRing A] (x : A) (n : ℕ) : A :=
      1 + ∑ j ∈ range n, (-1) ^ j * x ^ (j + 1) * p x j
    let R {A : Type} [_i : CommRing A] (v : A) (n : ℕ) : A :=
      ∑ j ∈ range n, 2 * v ^ (j + 1) * p (v ^ 2) j
    let q := AdjoinRoot.root ((Polynomial.X ^ 4 + 1 : Polynomial ℤ) ^ 3);
    q * iv q = 1 ∧
      p q 24 = 0 ∧
        p ((iv q) ^ 2) 12 = 0 ∧
          ∀ n : ℕ, (L q n = answer q ↔ 24 ≤ n) ∧ (R (iv q) n = answer q ↔ 12 ≤ n) :=
  by intro h iv answer p L R q; exact ⟨invQ, ends.1, ends.2, fun n ↦ ⟨equalL n, equalR n⟩⟩

end MetaMathlibExt
