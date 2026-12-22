/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Orders of contact of four sextic sections
-/
namespace SexticSectionOsculation
open Finset Polynomial
private abbrev J :=
  Fin 4

private abbrev N :=
  Fin 7

private def ev {K : Type*} [CommRing K] (c r : J → K) : K :=
  ∑ j : J, c j * r j

private def ok {K : Type*} [Field K] (m : N → J → K) (n : N) : Prop :=
  ∃ c : J → K, ev c (m n) ≠ 0 ∧ ∀ k : N, k < n → ev c (m k) = 0

private lemma cert {K : Type*} [Field K] (m : N → J → K) (e : J → N) (u : J → J → K)
    (d : K) (hd : d ≠ 0)
    (coord : ∀ (c : J → K) (j : J), ∑ i : J, ev c (m (e i)) * u i j = d * c j)
    (diag : ∀ i, ev (u i) (m (e i)) = d) (pre : ∀ i n, n < e i → ev (u i) (m n) = 0)
    (n : N) : ok m n ↔ ∃ i : J, e i = n := by
  constructor
  · rintro ⟨c, h, hz⟩; by_contra hn
    have reconstruction : d * ev c (m n) = ∑ i : J, ev c (m (e i)) * ev (u i) (m n) := by
      calc
        _ = ∑ j : J, (d * c j) * m n j := by
          unfold ev; rw [mul_sum]; apply sum_congr rfl
          intro j _; ring
        _ = ∑ j : J, ∑ i : J, (ev c (m (e i)) * u i j) * m n j := by
          simp only [← sum_mul, coord]
        _ = _ := by
          rw [sum_comm]; apply sum_congr rfl; intro i _
          change _ = ev c (m (e i)) * (∑ j : J, u i j * m n j); rw [mul_sum]
          apply sum_congr rfl; intro j _; ring
    have z : (∑ i : J, ev c (m (e i)) * ev (u i) (m n)) = 0 := by
      apply sum_eq_zero; intro i _
      rcases lt_or_gt_of_ne (show e i ≠ n from fun h => hn ⟨i, h⟩) with l | g
      · rw [hz _ l, zero_mul]
      · rw [pre _ _ g, mul_zero]
    exact (mul_ne_zero hd h) (reconstruction.trans z)
  · rintro ⟨i, rfl⟩; exact ⟨u i, fun z => hd ((diag i).symm.trans z), pre i⟩

private def jets {K : Type*} [Field K] (t x : K) : N → J → K :=
  ![![1, x ^ 2, x ^ 4 + x, t * x ^ 3 + x ^ 6],
    ![0, 2 * x, 4 * x ^ 3 + 1, 3 * t * x ^ 2 + 6 * x ^ 5],
    ![0, 1, 6 * x ^ 2, 3 * t * x + 15 * x ^ 4], ![0, 0, 4 * x, t + 20 * x ^ 3],
    ![0, 0, 1, 15 * x ^ 2], ![0, 0, 0, 6 * x], ![0, 0, 0, 1]]

private def infinity {K : Type*} [Field K] (t : K) : N → J → K :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, t], ![0, 1, 0, 0],
    ![0, 0, 1, 0], ![1, 0, 0, 0]]

private def d0 {K : Type*} [Field K] (t x : K) : K :=
  -t + 64 * x ^ 6 - x ^ 3 * (4 * t + 20)

private def d1 {K : Type*} [Field K] (t x : K) : K :=
  3 * x ^ 2 * (-t + 32 * x ^ 3 - 5)

private def d2 {K : Type*} [Field K] (t x : K) : K :=
  2 * x * (-t + 40 * x ^ 3)

private def d3 {K : Type*} [Field K] (_t x : K) : K :=
  6 * x * (8 * x ^ 3 - 1)

private def d4 {K : Type*} [Field K] (_t x : K) : K :=
  8 * x ^ 3 - 1

private def j0 : J → N :=
  ![0, 1, 2, 3]

private def u0 {K : Type*} [Field K] (t x : K) : J → J → K :=
  ![![-4 * t * x ^ 3 - t + 64 * x ^ 6 - 20 * x ^ 3, 0, 0, 0],
    ![-x * (-3 * t * x ^ 3 - t + 44 * x ^ 6 - 20 * x ^ 3), 6 * x ^ 2 * (-t + 10 * x ^ 3),
      -t - 20 * x ^ 3, 4 * x],
    ![x ^ 2 * (-2 * t * x ^ 3 - t + 24 * x ^ 6 - 20 * x ^ 3),
      8 * t * x ^ 3 - t - 56 * x ^ 6 - 20 * x ^ 3, 2 * x * (t + 20 * x ^ 3), -8 * x ^ 2],
    ![-x ^ 3 * (-t * x ^ 3 - t + 8 * x ^ 6 - 10 * x ^ 3),
      3 * x * (-2 * t * x ^ 3 + t + 8 * x ^ 6 + 5 * x ^ 3), -3 * x ^ 2 * (t + 8 * x ^ 3),
      (2 * x - 1) * (4 * x ^ 2 + 2 * x + 1)]]

private lemma case0 {K : Type*} [Field K] (t x : K) (hd : d0 t x ≠ 0) (n : N) :
    ok (jets t x) n ↔ ∃ i : J, j0 i = n := by
  apply cert (jets t x) j0 (u0 t x) (d0 t x) hd
  · intro c j; fin_cases j <;> simp [ev, j0, u0, jets, d0, Fin.sum_univ_succ] <;> ring
  · intro i; fin_cases i <;> simp [ev, j0, u0, jets, d0, Fin.sum_univ_succ] <;> ring
  · intro i k h
    fin_cases i <;> fin_cases k <;> try exact (False.elim ((by decide : ¬_) h))
    · change ev ((u0 t x) 1) ((jets t x) 0) = 0; simp [ev, u0, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u0 t x) 2) ((jets t x) 0) = 0; simp [ev, u0, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u0 t x) 2) ((jets t x) 1) = 0; simp [ev, u0, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u0 t x) 3) ((jets t x) 0) = 0; simp [ev, u0, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u0 t x) 3) ((jets t x) 1) = 0; simp [ev, u0, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u0 t x) 3) ((jets t x) 2) = 0; simp [ev, u0, jets, Fin.sum_univ_succ]
      ring

private def j1 : J → N :=
  ![0, 1, 2, 4]

private def u1 {K : Type*} [Field K] (t x : K) : J → J → K :=
  ![![3 * x ^ 2 * (-t + 32 * x ^ 3 - 5), 0, 0, 0],
    ![-x ^ 3 * (-2 * t + 61 * x ^ 3 - 15), 3 * x * (-t + 25 * x ^ 3), -15 * x ^ 2, 1],
    ![x ^ 4 * (-t + 26 * x ^ 3 - 15), -3 * x ^ 2 * (-t + 18 * x ^ 3 + 5), 30 * x ^ 3,
      -2 * x],
    ![-x ^ 3 * (-t * x ^ 3 - t + 8 * x ^ 6 - 10 * x ^ 3),
      3 * x * (-2 * t * x ^ 3 + t + 8 * x ^ 6 + 5 * x ^ 3), -3 * x ^ 2 * (t + 8 * x ^ 3),
      (2 * x - 1) * (4 * x ^ 2 + 2 * x + 1)]]

private lemma case1 {K : Type*} [Field K] (t x : K) (hd : d1 t x ≠ 0) (h0 : d0 t x = 0)
    (n : N) : ok (jets t x) n ↔ ∃ i : J, j1 i = n := by
  apply cert (jets t x) j1 (u1 t x) (d1 t x) hd
  · intro c j; fin_cases j <;> simp [ev, j1, u1, jets, d1, Fin.sum_univ_succ] <;> ring
  · intro i; fin_cases i <;> simp [ev, j1, u1, jets, d1, Fin.sum_univ_succ] <;> ring
  · intro i k h
    fin_cases i <;> fin_cases k <;> try exact (False.elim ((by decide : ¬_) h))
    · change ev ((u1 t x) 1) ((jets t x) 0) = 0; simp [ev, u1, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u1 t x) 2) ((jets t x) 0) = 0; simp [ev, u1, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u1 t x) 2) ((jets t x) 1) = 0; simp [ev, u1, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u1 t x) 3) ((jets t x) 0) = 0; simp [ev, u1, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u1 t x) 3) ((jets t x) 1) = 0; simp [ev, u1, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u1 t x) 3) ((jets t x) 2) = 0; simp [ev, u1, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u1 t x) 3) ((jets t x) 3) = 0
      calc
        _ = d0 t x := by simp [ev, u1, jets, d0, Fin.sum_univ_succ]; ring
        _ = 0 := h0

private def j2 : J → N :=
  ![0, 1, 3, 4]

private def u2 {K : Type*} [Field K] (t x : K) : J → J → K :=
  ![![2 * x * (-t + 40 * x ^ 3), 0, 0, 0],
    ![-x ^ 2 * (-t + 40 * x ^ 3), -t + 40 * x ^ 3, 0, 0],
    ![x ^ 4 * (-t + 26 * x ^ 3 - 15), -3 * x ^ 2 * (-t + 18 * x ^ 3 + 5), 30 * x ^ 3,
      -2 * x],
    ![-x ^ 2 * (-2 * t * x ^ 3 - t + 24 * x ^ 6 - 20 * x ^ 3),
      -8 * t * x ^ 3 + t + 56 * x ^ 6 + 20 * x ^ 3, -2 * x * (t + 20 * x ^ 3), 8 * x ^ 2]]

private lemma case2 {K : Type*} [Field K] (t x : K) (hd : d2 t x ≠ 0) (h0 : d0 t x = 0)
    (h1 : d1 t x = 0) (n : N) : ok (jets t x) n ↔ ∃ i : J, j2 i = n := by
  apply cert (jets t x) j2 (u2 t x) (d2 t x) hd
  · intro c j; fin_cases j <;> simp [ev, j2, u2, jets, d2, Fin.sum_univ_succ] <;> ring
  · intro i; fin_cases i <;> simp [ev, j2, u2, jets, d2, Fin.sum_univ_succ] <;> ring
  · intro i k h
    fin_cases i <;> fin_cases k <;> try exact (False.elim ((by decide : ¬_) h))
    · change ev ((u2 t x) 1) ((jets t x) 0) = 0; simp [ev, u2, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u2 t x) 2) ((jets t x) 0) = 0; simp [ev, u2, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u2 t x) 2) ((jets t x) 1) = 0; simp [ev, u2, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u2 t x) 2) ((jets t x) 2) = 0
      calc
        _ = d1 t x := by simp [ev, u2, jets, d1, Fin.sum_univ_succ]; ring
        _ = 0 := h1
    · change ev ((u2 t x) 3) ((jets t x) 0) = 0; simp [ev, u2, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u2 t x) 3) ((jets t x) 1) = 0; simp [ev, u2, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u2 t x) 3) ((jets t x) 2) = 0
      calc
        _ = -d0 t x := by simp [ev, u2, jets, d0, Fin.sum_univ_succ]; ring
        _ = 0 := by rw [h0, neg_zero]
    · change ev ((u2 t x) 3) ((jets t x) 3) = 0; simp [ev, u2, jets, Fin.sum_univ_succ]
      ring

private def j3 : J → N :=
  ![0, 1, 2, 5]

private def u3 {K : Type*} [Field K] (t x : K) : J → J → K :=
  ![![6 * x * (2 * x - 1) * (4 * x ^ 2 + 2 * x + 1), 0, 0, 0],
    ![-6 * x ^ 2 * (5 * x ^ 3 - 1), 36 * x ^ 3, -6 * x, 0],
    ![6 * x ^ 3 * (2 * x ^ 3 - 1), -6 * x * (4 * x ^ 3 + 1), 12 * x ^ 2, 0],
    ![-x ^ 3 * (-t * x ^ 3 - t + 8 * x ^ 6 - 10 * x ^ 3),
      3 * x * (-2 * t * x ^ 3 + t + 8 * x ^ 6 + 5 * x ^ 3), -3 * x ^ 2 * (t + 8 * x ^ 3),
      (2 * x - 1) * (4 * x ^ 2 + 2 * x + 1)]]

private lemma case3 {K : Type*} [Field K] (t x : K) (hd : d3 t x ≠ 0) (h0 : d0 t x = 0)
    (h1 : d1 t x = 0) (n : N) : ok (jets t x) n ↔ ∃ i : J, j3 i = n := by
  apply cert (jets t x) j3 (u3 t x) (d3 t x) hd
  · intro c j; fin_cases j <;> simp [ev, j3, u3, jets, d3, Fin.sum_univ_succ] <;> ring
  · intro i; fin_cases i <;> simp [ev, j3, u3, jets, d3, Fin.sum_univ_succ] <;> ring
  · intro i k h
    fin_cases i <;> fin_cases k <;> try exact (False.elim ((by decide : ¬_) h))
    · change ev ((u3 t x) 1) ((jets t x) 0) = 0; simp [ev, u3, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u3 t x) 2) ((jets t x) 0) = 0; simp [ev, u3, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u3 t x) 2) ((jets t x) 1) = 0; simp [ev, u3, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u3 t x) 3) ((jets t x) 0) = 0; simp [ev, u3, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u3 t x) 3) ((jets t x) 1) = 0; simp [ev, u3, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u3 t x) 3) ((jets t x) 2) = 0; simp [ev, u3, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u3 t x) 3) ((jets t x) 3) = 0
      calc
        _ = d0 t x := by simp [ev, u3, jets, d0, Fin.sum_univ_succ]; ring
        _ = 0 := h0
    · change ev ((u3 t x) 3) ((jets t x) 4) = 0
      calc
        _ = d1 t x := by simp [ev, u3, jets, d1, Fin.sum_univ_succ]; ring
        _ = 0 := h1

private def j4 : J → N :=
  ![0, 1, 2, 6]

private def u4 {K : Type*} [Field K] (t x : K) : J → J → K :=
  ![![(2 * x - 1) * (4 * x ^ 2 + 2 * x + 1), 0, 0, 0],
    ![-x * (5 * x ^ 3 - 1), 6 * x ^ 2, -1, 0],
    ![x ^ 2 * (2 * x ^ 3 - 1), -4 * x ^ 3 - 1, 2 * x, 0],
    ![-x ^ 3 * (-t * x ^ 3 - t + 8 * x ^ 6 - 10 * x ^ 3),
      3 * x * (-2 * t * x ^ 3 + t + 8 * x ^ 6 + 5 * x ^ 3), -3 * x ^ 2 * (t + 8 * x ^ 3),
      (2 * x - 1) * (4 * x ^ 2 + 2 * x + 1)]]

private lemma case4 {K : Type*} [Field K] (t x : K) (hd : d4 t x ≠ 0) (h0 : d0 t x = 0)
    (h1 : d1 t x = 0) (h3 : d3 t x = 0) (n : N) : ok (jets t x) n ↔ ∃ i : J, j4 i = n := by
  apply cert (jets t x) j4 (u4 t x) (d4 t x) hd
  · intro c j; fin_cases j <;> simp [ev, j4, u4, jets, d4, Fin.sum_univ_succ] <;> ring
  · intro i; fin_cases i <;> simp [ev, j4, u4, jets, d4, Fin.sum_univ_succ] <;> ring
  · intro i k h
    fin_cases i <;> fin_cases k <;> try exact (False.elim ((by decide : ¬_) h))
    · change ev ((u4 t x) 1) ((jets t x) 0) = 0; simp [ev, u4, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u4 t x) 2) ((jets t x) 0) = 0; simp [ev, u4, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u4 t x) 2) ((jets t x) 1) = 0; simp [ev, u4, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u4 t x) 3) ((jets t x) 0) = 0; simp [ev, u4, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u4 t x) 3) ((jets t x) 1) = 0; simp [ev, u4, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u4 t x) 3) ((jets t x) 2) = 0; simp [ev, u4, jets, Fin.sum_univ_succ]
      ring
    · change ev ((u4 t x) 3) ((jets t x) 3) = 0
      calc
        _ = d0 t x := by simp [ev, u4, jets, d0, Fin.sum_univ_succ]; ring
        _ = 0 := h0
    · change ev ((u4 t x) 3) ((jets t x) 4) = 0
      calc
        _ = d1 t x := by simp [ev, u4, jets, d1, Fin.sum_univ_succ]; ring
        _ = 0 := h1
    · change ev ((u4 t x) 3) ((jets t x) 5) = 0
      calc
        _ = d3 t x := by simp [ev, u4, jets, d3, Fin.sum_univ_succ]; ring
        _ = 0 := h3

private def j5 : J → N :=
  ![0, 2, 4, 6]

private def u5 {K : Type*} [Field K] (_t : K) : J → J → K :=
  ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]]

private lemma case5 {K : Type*} [Field K] (t : K) (n : N) :
    ok (infinity t) n ↔ ∃ i : J, j5 i = n := by
  apply cert (infinity t) j5 (u5 t) (1) (by norm_num)
  · intro c j; fin_cases j <;> simp [ev, j5, u5, infinity, Fin.sum_univ_succ]
  · intro i; fin_cases i <;> simp [ev, j5, u5, infinity, Fin.sum_univ_succ]
  · intro i k h
    fin_cases i <;> fin_cases k <;> try exact (False.elim ((by decide : ¬_) h))
    · change ev ((u5 t) 1) ((infinity t) 0) = 0
      simp [ev, u5, infinity, Fin.sum_univ_succ]
    · change ev ((u5 t) 1) ((infinity t) 1) = 0
      simp [ev, u5, infinity, Fin.sum_univ_succ]
    · change ev ((u5 t) 2) ((infinity t) 0) = 0
      simp [ev, u5, infinity, Fin.sum_univ_succ]
    · change ev ((u5 t) 2) ((infinity t) 1) = 0
      simp [ev, u5, infinity, Fin.sum_univ_succ]
    · change ev ((u5 t) 2) ((infinity t) 2) = 0
      simp [ev, u5, infinity, Fin.sum_univ_succ]
    · change ev ((u5 t) 2) ((infinity t) 3) = 0
      simp [ev, u5, infinity, Fin.sum_univ_succ]
    · change ev ((u5 t) 3) ((infinity t) 0) = 0
      simp [ev, u5, infinity, Fin.sum_univ_succ]
    · change ev ((u5 t) 3) ((infinity t) 1) = 0
      simp [ev, u5, infinity, Fin.sum_univ_succ]
    · change ev ((u5 t) 3) ((infinity t) 2) = 0
      simp [ev, u5, infinity, Fin.sum_univ_succ]
    · change ev ((u5 t) 3) ((infinity t) 3) = 0
      simp [ev, u5, infinity, Fin.sum_univ_succ]
    · change ev ((u5 t) 3) ((infinity t) 4) = 0
      simp [ev, u5, infinity, Fin.sum_univ_succ]
    · change ev ((u5 t) 3) ((infinity t) 5) = 0
      simp [ev, u5, infinity, Fin.sum_univ_succ]

private noncomputable def curvePoly {K : Type*} [Field K] (t : K) : K[X] :=
  C 64 * X ^ 6 - C (4 * (t + 5)) * X ^ 3 - C t

private def wt (e : J → N) : ℕ :=
  (∑ i : J, (e i).val) - 6

private def shape {K : Type*} [Field K] [DecidableEq K] (t x : K) : J → N :=
  if d0 t x ≠ 0 then j0
  else
    if x = 0 then j4
    else
      if t = -1 ∧ 8 * x ^ 3 = 1 then j2 else if t = -25 ∧ 8 * x ^ 3 = -5 then j3 else j1

private lemma localOrder {K : Type*} [Field K] [CharZero K] [DecidableEq K] (t x : K)
    (n : N) : ok (jets t x) n ↔ ∃ i : J, shape t x i = n := by
  unfold shape; split_ifs with a b c f
  · exact case0 t x a n
  · subst x
    exact case4 t 0 (by norm_num [d4]) (not_ne_iff.mp a) (by simp [d1]) (by simp [d3]) n
  · obtain ⟨rfl, h⟩ := c; apply case2 _ _ _ (not_ne_iff.mp a) _ n
    · unfold d2; apply mul_ne_zero (mul_ne_zero (by norm_num) b); intro e
      have bad : (6 : K) = 0 := by linear_combination e - 5 * h
      exact (by norm_num : (6 : K) ≠ 0) bad
    · unfold d1; rw [show -(-1 : K) + 32 * x ^ 3 - 5 = 0 by
      linear_combination 4 * h]
      ring
  · obtain ⟨rfl, h⟩ := f; apply case3 _ _ _ (not_ne_iff.mp a) _ n
    · unfold d3; apply mul_ne_zero (mul_ne_zero (by norm_num) b); rw [h]; norm_num
    · unfold d1; rw [show -(-25 : K) + 32 * x ^ 3 - 5 = 0 by
      linear_combination 4 * h]
      ring
  · apply case1 _ _ _ (not_ne_iff.mp a) n; intro d; unfold d1 at d
    have h :=
      (mul_eq_zero.mp d).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ b))
    have z := not_ne_iff.mp a; unfold d0 at z
    have eq : (8 * x ^ 3 - 1) * (8 * x ^ 3 + 5) = 0 := by
      linear_combination -z + (4 * x ^ 3 + 1) * h
    rcases mul_eq_zero.mp eq with e | e
    · apply c; exact ⟨by linear_combination 4 * e - h, sub_eq_zero.mp e⟩
    · apply f; exact ⟨by linear_combination 4 * e - h, by linear_combination e⟩

private noncomputable def sections {K : Type*} [Field K] (t x : K) (inf : Bool) :
    J → K[X] :=
  let Y : K[X] := X + C x
  if inf then ![X ^ 6, X ^ 4, X ^ 2 + X ^ 5, 1 + C t * X ^ 3]
  else ![1, Y ^ 2, Y ^ 4 + Y, Y ^ 6 + C t * Y ^ 3]

private lemma matrixEq {K : Type*} [Field K] (t x : K) (inf : Bool) (n : N) (j : J) :
    (sections t x inf j).coeff n.val = (if inf then infinity t else jets t x) n j := by
  cases inf <;> fin_cases n <;> fin_cases j <;>
      norm_num [sections, coeff_C_mul, coeff_one, coeff_X_add_C_pow, coeff_X_pow, coeff_X,
        jets, infinity, Nat.choose] <;>
    ring

private lemma beyond {K : Type*} [Field K] (t x : K) (inf : Bool) (j : J) (n : ℕ)
    (h : 7 ≤ n) : (sections t x inf j).coeff n = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  have d : (sections t x inf j).natDegree ≤ 6 := by
    cases inf <;> fin_cases j <;> dsimp [sections] <;> compute_degree!
  omega

private def orders {K : Type*} [Field K] (S : J → K[X]) (n : ℕ) : Prop :=
  ∃ c : J → K,
    let p := ∑ i : J, C (c i) * S i
    p.coeff n ≠ 0 ∧ ∀ l < n, p.coeff l = 0

private lemma actual {K : Type*} [Field K] [CharZero K] [DecidableEq K] (t x : K)
    (b : Bool) (n : ℕ) :
    orders (sections t x b) n ↔ ∃ i : J, ((if b then j5 else shape t x) i).val = n := by
  let M : N → J → K := if b then infinity t else jets t x
  let e : J → N := if b then j5 else shape t x
  have eq (u : N) : ok M u ↔ ∃ i : J, e i = u := by
    cases b <;>
      first
      | exact localOrder t x u
      | exact case5 t u
  have co (c : J → K) (u : N) :
    (∑ i : J, C (c i) * sections t x b i).coeff u.val = ev c (M u) := by
    simp only [finsetSum_coeff, coeff_C_mul, matrixEq]; rfl
  by_cases small : n < 7
  · let u : N := ⟨n, small⟩; constructor
    · rintro ⟨c, h, z⟩
      obtain ⟨i, hi⟩ :=
        (eq u).mp
          ⟨c, fun w => h ((co c u).trans w), fun l hl =>
            (co c l).symm.trans (z l.val hl)⟩
      exact ⟨i, congrArg Fin.val hi⟩
    · rintro ⟨i, hi⟩; obtain ⟨c, h, z⟩ := (eq u).mpr ⟨i, Fin.ext hi⟩
      refine ⟨c, fun w => h ((co c u).symm.trans w), ?_⟩; intro l hl
      exact (co c ⟨l, by omega⟩).trans (z _ hl)
  · constructor
    · rintro ⟨c, h, _⟩; exfalso; apply h
      simp only [finsetSum_coeff, coeff_C_mul, beyond t x b _ n (by omega), mul_zero,
        sum_const_zero]
    · rintro ⟨i, h⟩; have d := (e i).isLt; change (e i).val = n at h; omega

private lemma jetRoot {K : Type*} [Field K] (p : K[X]) (x : K) (m : ℕ)
    (hn : (p.comp (X + C x)).coeff m ≠ 0) (hz : ∀ l < m, (p.comp (X + C x)).coeff l = 0) :
    p.rootMultiplicity x = m := by
  let q := p.comp (X + C x)
  have ne : q ≠ 0 := by intro h; apply hn; change q.coeff m = 0; rw [h, coeff_zero]
  have tr := rootMultiplicity_comp_C_mul_X_add_C p (1 : K) x 0 isUnit_one
  have he : q.rootMultiplicity 0 = p.rootMultiplicity x := by simpa [q] using tr
  rw [← he]; apply le_antisymm
  · rw [rootMultiplicity_le_iff ne, map_zero, sub_zero, X_pow_dvd_iff]; intro a
    exact hn (a m (Nat.lt_succ_self _))
  · rw [le_rootMultiplicity_iff ne, map_zero, sub_zero, X_pow_dvd_iff]; exact hz

private lemma weightEq {K : Type*} [Field K] [CharZero K] [DecidableEq K] (t x : K) :
    (curvePoly t).rootMultiplicity x = wt (shape t x) := by
  let q : K[X] := (curvePoly t).comp (X + C x)
  have coeffs (n : Fin 4) :
    q.coeff n.val =
      (![d0 t x, 4 * d1 t x, 12 * x * (80 * x ^ 3 - t - 5), 4 * (320 * x ^ 3 - t - 5)] :
          J → K)
        n := by
    have form : q = C 64 * (X + C x) ^ 6 - C (4 * (t + 5)) * (X + C x) ^ 3 - C t := by
      simp only [q, curvePoly, sub_comp, mul_comp, C_comp, X_pow_comp]
    rw [form]
    fin_cases n <;> simp only [coeff_sub, coeff_C_mul, coeff_X_add_C_pow, coeff_C] <;>
        norm_num [d0, d1, Nat.choose] <;>
      ring
  have c0 : q.coeff 0 = d0 t x := coeffs 0; have c1 : q.coeff 1 = 4 * d1 t x := coeffs 1
  have c2 : q.coeff 2 = 12 * x * (80 * x ^ 3 - t - 5) := coeffs 2
  have c3 : q.coeff 3 = 4 * (320 * x ^ 3 - t - 5) := coeffs 3
  unfold shape; split_ifs with a b c f
  · change _ = 0
    apply jetRoot
    · exact fun z => a (c0.symm.trans z)
    · omega
  · subst x; have t0 : t = 0 := by have h := not_ne_iff.mp a; simpa [d0] using h
    change _ = 3
    apply jetRoot
    · change q.coeff 3 ≠ 0; rw [c3, t0]; norm_num
    · intro l h
      interval_cases l <;> change q.coeff _ = 0 <;>
        first
        | exact c0.trans (not_ne_iff.mp a)
        | simp [c1, d1]
        | simp [c2]
  · obtain ⟨tt, xx⟩ := c; change _ = 2; apply jetRoot
    · change q.coeff 2 ≠ 0; rw [c2]; apply mul_ne_zero (mul_ne_zero (by norm_num) b)
      rw [tt]; intro z; have bad : (6 : K) = 0 := by linear_combination z - 10 * xx
      exact (by norm_num : (6 : K) ≠ 0) bad
    · intro l h; interval_cases l
      · exact c0.trans (not_ne_iff.mp a)
      · change q.coeff 1 = 0; rw [c1]; unfold d1
        rw [tt, show -(-1 : K) + 32 * x ^ 3 - 5 = 0 by linear_combination 4 * xx]; ring
  · obtain ⟨tt, xx⟩ := f; change _ = 2; apply jetRoot
    · change q.coeff 2 ≠ 0; rw [c2]; apply mul_ne_zero (mul_ne_zero (by norm_num) b)
      rw [tt]; intro z; have bad : (-30 : K) = 0 := by linear_combination z - 10 * xx
      exact (by norm_num : (-30 : K) ≠ 0) bad
    · intro l h; interval_cases l
      · exact c0.trans (not_ne_iff.mp a)
      · change q.coeff 1 = 0; rw [c1]; unfold d1
        rw [tt, show -(-25 : K) + 32 * x ^ 3 - 5 = 0 by linear_combination 4 * xx]; ring
  · change _ = 1; apply jetRoot
    · change q.coeff 1 ≠ 0; rw [c1]; apply mul_ne_zero (by norm_num); intro d
      unfold d1 at d
      have h :=
        (mul_eq_zero.mp d).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ b))
      have z := not_ne_iff.mp a; unfold d0 at z
      have eq : (8 * x ^ 3 - 1) * (8 * x ^ 3 + 5) = 0 := by
        linear_combination -z + (4 * x ^ 3 + 1) * h
      rcases mul_eq_zero.mp eq with e | e
      · exact c ⟨by linear_combination 4 * e - h, sub_eq_zero.mp e⟩
      · exact f ⟨by linear_combination 4 * e - h, by linear_combination e⟩
    · intro l h; have l0 : l = 0 := by omega
      subst l; exact c0.trans (not_ne_iff.mp a)

/--
**Osculation jumps in a family of sextic sections.** Over an algebraically closed field of
characteristic zero, take the degree-six sections on the projective line whose affine
polynomials span $1,x^2,x^4+x,x^6+tx^3$. At a point $P$ let its vanishing sequence consist
of the four distinct orders of nonzero sections in a local trivialization: at a finite point
the order of vanishing of the affine polynomial there, and at infinity the order at $u=0$ of
$u^6f(1/u)$, where $f$ is the affine polynomial. Its weight is the sum of those orders minus six.

Infinity has orders $0,2,4,6$. Let $W=64x^6-4(t+5)x^3-t$. A finite point $x$ with
$W(x)\neq 0$ has orders $0,1,2,3$. A root $x$ of $W$ has orders $0,1,2,6$ if $x=0$; $0,1,3,4$
if $t=-1$ and $8x^3=1$; $0,1,2,5$ if $t=-25$ and $8x^3=-5$; and $0,1,2,4$ otherwise. The
weight of every finite point $x$ equals the multiplicity of $x$ as a root of $W$, and $6$ (the
weight of infinity) plus the weights of the distinct roots of $W$ is $12$.

Source: José Felipe Voloch, [The Brill-Segre formula and the abc conjecture](https://swc-math.github.io/aws/1998/98VolochLN.pdf#page=2), pp. 1–2, the vanishing sequence and the Brill–Segre weight. The sextic sections and the two different kinds of weight-two point are derived here.
-/
public theorem osculation_jumps_for_a_quartet_of_sextic_sections (K : Type*) [Field K]
    [CharZero K] [IsAlgClosed K] [DecidableEq K] (t : K) :
    let W : K[X] := C 64 * X ^ 6 - C (4 * (t + 5)) * X ^ 3 - C t
    let L (x : K) : Fin 4 → Fin 7 :=
      if W.eval x ≠ 0 then ![0, 1, 2, 3]
      else
        if x = 0 then ![0, 1, 2, 6]
        else
          if t = -1 ∧ 8 * x ^ 3 = 1 then ![0, 1, 3, 4]
          else if t = -25 ∧ 8 * x ^ 3 = -5 then ![0, 1, 2, 5] else ![0, 1, 2, 4]
    let S (x : K) (inf : Bool) : Fin 4 → K[X] :=
      let Y := X + C x
      if inf then ![X ^ 6, X ^ 4, X ^ 2 + X ^ 5, 1 + C t * X ^ 3]
      else ![1, Y ^ 2, Y ^ 4 + Y, Y ^ 6 + C t * Y ^ 3]
    (∀ x inf n,
        (∃ c : Fin 4 → K,
            let p := ∑ i : Fin 4, C (c i) * S x inf i
            p.coeff n ≠ 0 ∧ ∀ k < n, p.coeff k = 0) ↔
          ∃ i : Fin 4,
            ((if inf then (![0, 2, 4, 6] : Fin 4 → Fin 7) else L x) i).val = n) ∧
      (∀ x, W.rootMultiplicity x = (∑ i : Fin 4, (L x i).val) - 6) ∧
        6 + (∑ x ∈ W.roots.toFinset, ((∑ i : Fin 4, (L x i).val) - 6)) = 12 := by
  intro W L S
  have pol (x : K) : W.eval x = d0 t x := by
    change (curvePoly t).eval x = _
    simp [curvePoly, d0]; ring
  have eq (x : K) : L x = shape t x := by dsimp only [L, shape]; rw [pol]; rfl
  have weights (x : K) : W.rootMultiplicity x = (∑ i : Fin 4, (L x i).val) - 6 := by
    rw [eq]; exact weightEq t x
  refine ⟨?_, weights, ?_⟩
  · intro x inf n; rw [eq]; exact actual t x inf n
  · simp_rw [← weights, ← Polynomial.count_roots]
    rw [Multiset.toFinset_sum_count_eq, ← (IsAlgClosed.splits W).natDegree_eq_card_roots]
    have deg : W.natDegree = 6 := by dsimp [W]; compute_degree!
    rw [deg]


end SexticSectionOsculation
