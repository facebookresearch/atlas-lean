/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic

/-!
# Reduction of an integral plane eliminant and its Newton polygon
-/
namespace TropicalEliminantPrimeSupports
open Polynomial Finset
private noncomputable def f {R : Type*} [CommRing R] (x : R) : R[X] :=
  X ^ 2 * (X - 1) * (X - 3) ^ 3 - C x

private noncomputable def g {R : Type*} [CommRing R] (y : R) : R[X] :=
  X ^ 5 * (X - 1) ^ 2 * (X - 2) * (X - 3) - C y

private def lead0 {R : Type*} [CommRing R] (_x _y : R) : R :=
  1

private noncomputable def r0 {R : Type*} [CommRing R] (_x y : R) : R[X] :=
  C (1) * X ^ 9 + C (-7) * X ^ 8 + C (17) * X ^ 7 + C (-17) * X ^ 6 + C (6) * X ^ 5 +
    C (-y)

private lemma coeff0 {R : Type*} [CommRing R] (x y : R) : (r0 x y).coeff 9 = lead0 x y :=
  by unfold r0 lead0; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; norm_num

private def lead1 {R : Type*} [CommRing R] (_x _y : R) : R :=
  1

private noncomputable def r1 {R : Type*} [CommRing R] (x _y : R) : R[X] :=
  C (1) * X ^ 6 + C (-10) * X ^ 5 + C (36) * X ^ 4 + C (-54) * X ^ 3 + C (27) * X ^ 2 +
    C (-x)

private lemma coeff1 {R : Type*} [CommRing R] (x y : R) : (r1 x y).coeff 6 = lead1 x y :=
  by unfold r1 lead1; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; norm_num

private def lead2 {R : Type*} [CommRing R] (_x _y : R) : R :=
  135

private noncomputable def r2 {R : Type*} [CommRing R] (x y : R) : R[X] :=
  C (135) * X ^ 5 + C (-891) * X ^ 4 + C (x + 1809) * X ^ 3 + C (3 * x - 1053) * X ^ 2 +
      C (11 * x) * X ^ 1 +
    C (39 * x - y)

private lemma coeff2 {R : Type*} [CommRing R] (x y : R) : (r2 x y).coeff 5 = lead2 x y :=
  by unfold r2 lead2; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; norm_num

private def lead3 {R : Type*} [CommRing R] (x _y : R) : R :=
  2916 - 135 * x

private noncomputable def r3 {R : Type*} [CommRing R] (x y : R) : R[X] :=
  C (2916 - 135 * x) * X ^ 4 + C (54 * x - 11664) * X ^ 3 + C (8748 - 108 * x) * X ^ 2 +
      C (-216 * x + 135 * y) * X ^ 1 +
    C (-324 * x - 459 * y)

private lemma coeff3 {R : Type*} [CommRing R] (x y : R) : (r3 x y).coeff 4 = lead3 x y :=
  by unfold r3 lead3; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; norm_num

private def lead4 {R : Type*} [CommRing R] (x _y : R) : R :=
  x ^ 3 + 1323 * x ^ 2 + 8748 * x

private noncomputable def r4 {R : Type*} [CommRing R] (x y : R) : R[X] :=
  C (x ^ 3 + 1323 * x ^ 2 + 8748 * x) * X ^ 3 +
        C (3 * x ^ 3 - 729 * x ^ 2 + 135 * x * y - 8748 * x - 2916 * y) * X ^ 2 +
      C (11 * x ^ 3 + 540 * x ^ 2 - 1296 * x * y + 17496 * y) * X ^ 1 +
    C (39 * x ^ 3 - x ^ 2 * y + 324 * x ^ 2 + 2889 * x * y - 26244 * y)

private lemma coeff4 {R : Type*} [CommRing R] (x y : R) : (r4 x y).coeff 3 = lead4 x y :=
  by unfold r4 lead4; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; norm_num

private def lead5 {R : Type*} [CommRing R] (x y : R) : R :=
  121 * x ^ 4 - 16 * x ^ 3 * y + 243 * x ^ 3 - 11772 * x ^ 2 * y - 135 * x * y ^ 2 -
      69984 * x * y +
    2916 * y ^ 2

private noncomputable def r5 {R : Type*} [CommRing R] (x y : R) : R[X] :=
  C
          (121 * x ^ 4 - 16 * x ^ 3 * y + 243 * x ^ 3 - 11772 * x ^ 2 * y -
                135 * x * y ^ 2 -
              69984 * x * y +
            2916 * y ^ 2) *
        X ^ 2 +
      C
          (362 * x ^ 4 + 53 * x ^ 3 * y + 1944 * x ^ 3 + 39312 * x ^ 2 * y +
                1296 * x * y ^ 2 +
              236196 * x * y -
            17496 * y ^ 2) *
        X ^ 1 +
    C
      (-x ^ 5 + 3 * x ^ 4 - 181 * x ^ 3 * y + x ^ 2 * y ^ 2 - 43578 * x ^ 2 * y -
            2889 * x * y ^ 2 -
          236196 * x * y +
        26244 * y ^ 2)

private lemma coeff5 {R : Type*} [CommRing R] (x y : R) : (r5 x y).coeff 2 = lead5 x y :=
  by unfold r5 lead5; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; norm_num

private def lead6 {R : Type*} [CommRing R] (x y : R) : R :=
  121 * x ^ 6 - 16 * x ^ 5 * y + 486 * x ^ 5 + 25262 * x ^ 4 * y + 5017 * x ^ 3 * y ^ 2 +
                102546 * x ^ 3 * y +
              16 * x ^ 2 * y ^ 3 +
            574857 * x ^ 2 * y ^ 2 -
          28782 * x * y ^ 3 +
        2598156 * x * y ^ 2 +
      135 * y ^ 4 +
    52488 * y ^ 3

private noncomputable def r6 {R : Type*} [CommRing R] (x y : R) : R[X] :=
  C
        (121 * x ^ 6 - 16 * x ^ 5 * y + 486 * x ^ 5 + 25262 * x ^ 4 * y +
                        5017 * x ^ 3 * y ^ 2 +
                      102546 * x ^ 3 * y +
                    16 * x ^ 2 * y ^ 3 +
                  574857 * x ^ 2 * y ^ 2 -
                28782 * x * y ^ 3 +
              2598156 * x * y ^ 2 +
            135 * y ^ 4 +
          52488 * y ^ 3) *
      X ^ 1 +
    C
      (x ^ 6 - 101 * x ^ 5 * y - 14667 * x ^ 4 * y - 8287 * x ^ 3 * y ^ 2 -
                    59049 * x ^ 3 * y -
                  155 * x ^ 2 * y ^ 3 -
                984393 * x ^ 2 * y ^ 2 +
              82053 * x * y ^ 3 -
            4487724 * x * y ^ 2 -
          459 * y ^ 4 -
        157464 * y ^ 3)

private lemma coeff6 {R : Type*} [CommRing R] (x y : R) : (r6 x y).coeff 1 = lead6 x y :=
  by unfold r6 lead6; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; norm_num

private def lead7 {R : Type*} [CommRing R] (x y : R) : R :=
  -x ^ 9 - 4 * x ^ 8 - 494 * x ^ 7 * y + 3 * x ^ 6 * y ^ 2 - 1978 * x ^ 6 * y -
                          61214 * x ^ 5 * y ^ 2 -
                        3092 * x ^ 4 * y ^ 3 +
                      152685 * x ^ 4 * y ^ 2 -
                    3 * x ^ 3 * y ^ 4 -
                  1410966 * x ^ 3 * y ^ 3 +
                1594323 * x ^ 3 * y ^ 2 +
              64431 * x ^ 2 * y ^ 4 -
            18672606 * x ^ 2 * y ^ 3 -
          510 * x * y ^ 5 -
        516132 * x * y ^ 4 -
      51018336 * x * y ^ 3 +
    y ^ 6

private noncomputable def r7 {R : Type*} [CommRing R] (x y : R) : R[X] :=
  C
    (-x ^ 9 - 4 * x ^ 8 - 494 * x ^ 7 * y + 3 * x ^ 6 * y ^ 2 - 1978 * x ^ 6 * y -
                            61214 * x ^ 5 * y ^ 2 -
                          3092 * x ^ 4 * y ^ 3 +
                        152685 * x ^ 4 * y ^ 2 -
                      3 * x ^ 3 * y ^ 4 -
                    1410966 * x ^ 3 * y ^ 3 +
                  1594323 * x ^ 3 * y ^ 2 +
                64431 * x ^ 2 * y ^ 4 -
              18672606 * x ^ 2 * y ^ 3 -
            510 * x * y ^ 5 -
          516132 * x * y ^ 4 -
        51018336 * x * y ^ 3 +
      y ^ 6)

private lemma coeff7 {R : Type*} [CommRing R] (x y : R) : (r7 x y).coeff 0 = lead7 x y :=
  by unfold r7 lead7; exact coeff_C_zero

private noncomputable def q0 {R : Type*} [CommRing R] (_x _y : R) : R[X] :=
  C (1) * X ^ 3 + C (3) * X ^ 2 + C (11) * X ^ 1 + C (39)

private lemma division0 {R : Type*} [CommRing R] (x y : R) :
    C ((lead1 x y) ^ 4) * r0 x y = C ((lead0 x y) ^ 2) * r2 x y + r1 x y * q0 x y := by
  simp only [r0, r1, r2, q0, lead0, lead1, map_add, map_sub, map_mul, map_pow, map_neg,
    map_ofNat, map_one]
  ring

private noncomputable def q1 {R : Type*} [CommRing R] (_x _y : R) : R[X] :=
  C (135) * X ^ 1 + C (-459)

private lemma division1 {R : Type*} [CommRing R] (x y : R) :
    C ((lead2 x y) ^ 2) * r1 x y = C ((lead1 x y) ^ 2) * r3 x y + r2 x y * q1 x y := by
  simp only [r1, r2, r3, q1, lead1, lead2, map_add, map_sub, map_mul, map_pow, map_neg,
    map_ofNat, map_one]
  ring

private noncomputable def q2 {R : Type*} [CommRing R] (x _y : R) : R[X] :=
  C (393660 - 18225 * x) * X ^ 1 + C (112995 * x - 1023516)

private lemma division2 {R : Type*} [CommRing R] (x y : R) :
    C ((lead3 x y) ^ 2) * r2 x y = C ((lead2 x y) ^ 2) * r4 x y + r3 x y * q2 x y := by
  simp only [r2, r3, r4, q2, lead2, lead3, map_add, map_sub, map_mul, map_pow, map_neg,
    map_ofNat]
  ring

private noncomputable def q3 {R : Type*} [CommRing R] (x y : R) : R[X] :=
  C (-135 * x ^ 4 - 175689 * x ^ 3 + 2676888 * x ^ 2 + 25509168 * x) * X ^ 1 +
    C
      (459 * x ^ 4 - 47385 * x ^ 3 + 18225 * x ^ 2 * y - 14014296 * x ^ 2 -
            787320 * x * y -
          76527504 * x +
        8503056 * y)

private lemma division3 {R : Type*} [CommRing R] (x y : R) :
    C ((lead4 x y) ^ 2) * r3 x y = C ((lead3 x y) ^ 2) * r5 x y + r4 x y * q3 x y := by
  simp only [r3, r4, r5, q3, lead3, lead4, map_add, map_sub, map_mul, map_pow, map_neg,
    map_ofNat]
  ring

private noncomputable def q4 {R : Type*} [CommRing R] (x y : R) : R[X] :=
  C
        (121 * x ^ 7 - 16 * x ^ 6 * y + 160326 * x ^ 6 - 32940 * x ^ 5 * y +
                          1379997 * x ^ 5 -
                        135 * x ^ 4 * y ^ 2 -
                      15784308 * x ^ 4 * y +
                    2125764 * x ^ 4 -
                  175689 * x ^ 3 * y ^ 2 -
                195570288 * x ^ 3 * y +
              2676888 * x ^ 2 * y ^ 2 -
            612220032 * x ^ 2 * y +
          25509168 * x * y ^ 2) *
      X ^ 1 +
    C
      (x ^ 7 - 101 * x ^ 6 * y - 568350 * x ^ 6 - 116748 * x ^ 5 * y - 6974343 * x ^ 5 -
                            3861 * x ^ 4 * y ^ 2 -
                          44517843 * x ^ 4 * y -
                        19131876 * x ^ 4 -
                      3132513 * x ^ 3 * y ^ 2 -
                    503097480 * x ^ 3 * y -
                  18225 * x ^ 2 * y ^ 3 +
                35744328 * x ^ 2 * y ^ 2 -
              1454022576 * x ^ 2 * y +
            787320 * x * y ^ 3 +
          331619184 * x * y ^ 2 -
        8503056 * y ^ 3)

private lemma division4 {R : Type*} [CommRing R] (x y : R) :
    C ((lead5 x y) ^ 2) * r4 x y = C ((lead4 x y) ^ 2) * r6 x y + r5 x y * q4 x y := by
  simp only [r4, r5, r6, q4, lead4, lead5, map_add, map_sub, map_mul, map_pow, map_neg,
    map_ofNat]
  ring

private noncomputable def q5 {R : Type*} [CommRing R] (x y : R) : R[X] :=
  C
        (14641 * x ^ 10 - 3872 * x ^ 9 * y + 88209 * x ^ 9 + 256 * x ^ 8 * y ^ 2 +
                                                        1620626 * x ^ 8 * y +
                                                      118098 * x ^ 8 +
                                                    374882 * x ^ 7 * y ^ 2 +
                                                  4357476 * x ^ 7 * y -
                                                76176 * x ^ 6 * y ^ 3 -
                                              226841202 * x ^ 6 * y ^ 2 -
                                            9093546 * x ^ 6 * y -
                                          256 * x ^ 5 * y ^ 4 -
                                        75193596 * x ^ 5 * y ^ 3 -
                                      2519623017 * x ^ 5 * y ^ 2 -
                                    388800 * x ^ 4 * y ^ 4 -
                                  7100719524 * x ^ 4 * y ^ 3 -
                                6545227356 * x ^ 4 * y ^ 2 -
                              4320 * x ^ 3 * y ^ 5 +
                            273918834 * x ^ 3 * y ^ 4 -
                          70504506000 * x ^ 3 * y ^ 3 +
                        2343006 * x ^ 2 * y ^ 5 +
                      2721922704 * x ^ 2 * y ^ 4 -
                    181829349504 * x ^ 2 * y ^ 3 -
                  18225 * x * y ^ 6 -
                100462032 * x * y ^ 5 +
              3902902704 * x * y ^ 4 +
            393660 * y ^ 6 +
          153055008 * y ^ 5) *
      X ^ 1 +
    C
      (43681 * x ^ 10 + 12858 * x ^ 9 * y + 410913 * x ^ 9 - 2464 * x ^ 8 * y ^ 2 +
                                                      15707272 * x ^ 8 * y +
                                                    944784 * x ^ 8 +
                                                  2262082 * x ^ 7 * y ^ 2 +
                                                144695322 * x ^ 7 * y +
                                              123485 * x ^ 6 * y ^ 3 +
                                            1151568954 * x ^ 6 * y ^ 2 +
                                          328489587 * x ^ 6 * y -
                                        1632 * x ^ 5 * y ^ 4 +
                                      125446104 * x ^ 5 * y ^ 3 +
                                    11108265075 * x ^ 5 * y ^ 2 +
                                  4079430 * x ^ 4 * y ^ 4 +
                                11369316330 * x ^ 4 * y ^ 3 +
                              26229801996 * x ^ 4 * y ^ 2 -
                            378 * x ^ 3 * y ^ 5 +
                          376527042 * x ^ 3 * y ^ 4 +
                        114714728496 * x ^ 3 * y ^ 3 -
                      26148501 * x ^ 2 * y ^ 5 -
                    5271894720 * x ^ 2 * y ^ 4 +
                  299605178160 * x ^ 2 * y ^ 3 +
                112995 * x * y ^ 6 +
              310833936 * x * y ^ 5 -
            30993639120 * x * y ^ 4 -
          1023516 * y ^ 6 -
        459165024 * y ^ 5)

private lemma division5 {R : Type*} [CommRing R] (x y : R) :
    C ((lead6 x y) ^ 2) * r5 x y = C ((lead5 x y) ^ 2) * r7 x y + r6 x y * q5 x y := by
  simp only [r5, r6, r7, q5, lead5, lead6, map_add, map_sub, map_mul, map_pow, map_neg,
    map_ofNat]
  ring

private lemma step {R : Type*} [CommRing R] [IsDomain R] {a b c q : R[X]} {la lb z : R}
    {m n e d : ℕ} (hb : b.natDegree ≤ n) (hc : c.natDegree ≤ e) (hq : q.natDegree + n ≤ m)
    (hdeg : e + d = m) (hcoeff : b.coeff n = lb) (nz : lb ≠ 0)
    (div : C (lb ^ (m - n + 1)) * a = C (la ^ 2) * c + b * q)
    (tail : b.resultant c n e = lb ^ (2 * e) * z) (even1 : (-1 : R) ^ (n * d) = 1)
    (even2 : (-1 : R) ^ (e * n) = 1) (hex : (m - n + 1) * n = d + 2 * e) :
    a.resultant b m n = la ^ (2 * n) * z := by
  have rc : (C (la ^ 2) * c).natDegree ≤ e := (natDegree_C_mul_le ..).trans hc
  have h := congrArg (fun a : R[X] => a.resultant b m n) div
  change
    (C (lb ^ (m - n + 1)) * a).resultant b m n =
      (C (la ^ 2) * c + b * q).resultant b m n at h
  rw [resultant_C_mul_left, resultant_add_mul_left _ _ _ _ _ hq hb] at h
  have eq :
    (C (la ^ 2) * c).resultant b m n = lb ^ d * (la ^ 2) ^ n * c.resultant b e n := by
    rw [← hdeg, resultant_add_left_deg _ _ _ _ _ rc, hcoeff, even1, one_mul,
      resultant_C_mul_left, mul_assoc]
  rw [eq, resultant_comm c b, even2, one_mul, tail, ← pow_mul, hex, ← pow_mul,
    pow_add] at h
  apply mul_left_cancel₀ (pow_ne_zero (d + 2 * e) nz)
  linear_combination (norm := ring_nf) h

private abbrev B :=
  (ℤ[X])[X]

private noncomputable def xx : B :=
  C (X : ℤ[X])

private noncomputable def yy : B :=
  X

private noncomputable def sample : B →+* ℤ :=
  (evalRingHom 1).comp (evalRingHom 1)

private lemma sx : sample xx = 1 := by simp [sample, xx]

private lemma sy : sample yy = 1 := by simp [sample, yy]

private lemma nz1 : lead1 xx yy ≠ 0 := by
  intro h; have a := congrArg sample h
  change sample (lead1 xx yy) = sample 0 at a
  norm_num [lead1, map_pow, map_mul, map_add, map_sub, sx, sy, map_ofNat] at a

private lemma nz2 : lead2 xx yy ≠ 0 := by
  intro h; have a := congrArg sample h
  change sample (lead2 xx yy) = sample 0 at a
  norm_num [lead2, map_pow, map_mul, map_add, map_sub, sx, sy, map_ofNat] at a

private lemma nz3 : lead3 xx yy ≠ 0 := by
  intro h; have a := congrArg sample h
  change sample (lead3 xx yy) = sample 0 at a
  norm_num [lead3, map_pow, map_mul, map_add, map_sub, sx, sy, map_ofNat] at a

private lemma nz4 : lead4 xx yy ≠ 0 := by
  intro h; have a := congrArg sample h
  change sample (lead4 xx yy) = sample 0 at a
  norm_num [lead4, map_pow, map_mul, map_add, map_sub, sx, sy, map_ofNat] at a

private lemma nz5 : lead5 xx yy ≠ 0 := by
  intro h; have a := congrArg sample h
  change sample (lead5 xx yy) = sample 0 at a
  norm_num [lead5, map_pow, map_mul, map_add, map_sub, sx, sy, map_ofNat] at a

private lemma nz6 : lead6 xx yy ≠ 0 := by
  intro h; have a := congrArg sample h
  change sample (lead6 xx yy) = sample 0 at a
  norm_num [lead6, map_pow, map_mul, map_add, map_sub, sx, sy, map_ofNat] at a

private def elim {R : Type*} [CommRing R] (x y : R) : R :=
  x ^ 9 + 4 * x ^ 8 + 494 * x ^ 7 * y - 3 * x ^ 6 * y ^ 2 + 1978 * x ^ 6 * y +
                          61214 * x ^ 5 * y ^ 2 +
                        3092 * x ^ 4 * y ^ 3 -
                      152685 * x ^ 4 * y ^ 2 +
                    3 * x ^ 3 * y ^ 4 +
                  1410966 * x ^ 3 * y ^ 3 -
                1594323 * x ^ 3 * y ^ 2 -
              64431 * x ^ 2 * y ^ 4 +
            18672606 * x ^ 2 * y ^ 3 +
          510 * x * y ^ 5 +
        516132 * x * y ^ 4 +
      51018336 * x * y ^ 3 -
    y ^ 6

private lemma last :
    (r6 xx yy).resultant (r7 xx yy) 1 0 = (lead6 xx yy) ^ 0 * (lead7 xx yy) := by
  change (r6 xx yy).resultant (C (lead7 xx yy)) 1 0 = _; rw [resultant_C_right]; ring

private lemma res5 :
    (r5 xx yy).resultant (r6 xx yy) 2 1 = (lead5 xx yy) ^ 2 * (lead7 xx yy) := by
  apply
    step (m := 2) (n := 1) (e := 0) (d := 2) (lb := lead6 xx yy) (la := lead5 xx yy) (q :=
      q5 xx yy) (c := r7 xx yy)
  · unfold r6; compute_degree
  · unfold r7; compute_degree
  · have h : (q5 xx yy).natDegree ≤ 1 := by unfold q5; compute_degree
    omega
  · decide
  · exact coeff6 ..
  · exact nz6
  · exact division5 ..
  · exact last
  · norm_num
  · norm_num
  · decide

private lemma res4 :
    (r4 xx yy).resultant (r5 xx yy) 3 2 = (lead4 xx yy) ^ 4 * (lead7 xx yy) := by
  apply
    step (m := 3) (n := 2) (e := 1) (d := 2) (lb := lead5 xx yy) (la := lead4 xx yy) (q :=
      q4 xx yy) (c := r6 xx yy)
  · unfold r5; compute_degree
  · unfold r6; compute_degree
  · have h : (q4 xx yy).natDegree ≤ 1 := by unfold q4; compute_degree
    omega
  · decide
  · exact coeff5 ..
  · exact nz5
  · exact division4 ..
  · exact res5
  · norm_num
  · norm_num
  · decide

private lemma res3 :
    (r3 xx yy).resultant (r4 xx yy) 4 3 = (lead3 xx yy) ^ 6 * (lead7 xx yy) := by
  apply
    step (m := 4) (n := 3) (e := 2) (d := 2) (lb := lead4 xx yy) (la := lead3 xx yy) (q :=
      q3 xx yy) (c := r5 xx yy)
  · unfold r4; compute_degree
  · unfold r5; compute_degree
  · have h : (q3 xx yy).natDegree ≤ 1 := by unfold q3; compute_degree
    omega
  · decide
  · exact coeff4 ..
  · exact nz4
  · exact division3 ..
  · exact res4
  · norm_num
  · norm_num
  · decide

private lemma res2 :
    (r2 xx yy).resultant (r3 xx yy) 5 4 = (lead2 xx yy) ^ 8 * (lead7 xx yy) := by
  apply
    step (m := 5) (n := 4) (e := 3) (d := 2) (lb := lead3 xx yy) (la := lead2 xx yy) (q :=
      q2 xx yy) (c := r4 xx yy)
  · unfold r3; compute_degree
  · unfold r4; compute_degree
  · have h : (q2 xx yy).natDegree ≤ 1 := by unfold q2; compute_degree
    omega
  · decide
  · exact coeff3 ..
  · exact nz3
  · exact division2 ..
  · exact res3
  · norm_num
  · norm_num
  · decide

private lemma res1 :
    (r1 xx yy).resultant (r2 xx yy) 6 5 = (lead1 xx yy) ^ 10 * (lead7 xx yy) := by
  apply
    step (m := 6) (n := 5) (e := 4) (d := 2) (lb := lead2 xx yy) (la := lead1 xx yy) (q :=
      q1 xx yy) (c := r3 xx yy)
  · unfold r2; compute_degree
  · unfold r3; compute_degree
  · have h : (q1 xx yy).natDegree ≤ 1 := by unfold q1; compute_degree
    omega
  · decide
  · exact coeff2 ..
  · exact nz2
  · exact division1 ..
  · exact res2
  · norm_num
  · norm_num
  · decide

private lemma res0 :
    (r0 xx yy).resultant (r1 xx yy) 9 6 = (lead0 xx yy) ^ 12 * lead7 xx yy := by
  have d := division0 xx yy; simp only [lead0, lead1, one_pow, map_one, one_mul] at d
  have hq : (q0 xx yy).natDegree + 6 ≤ 9 := by
    have h : (q0 xx yy).natDegree ≤ 3 := by unfold q0; compute_degree
    omega
  have hb : (r1 xx yy).natDegree ≤ 6 := by unfold r1; compute_degree
  have hc : (r2 xx yy).natDegree ≤ 5 := by unfold r2; compute_degree
  rw [d, resultant_add_mul_left _ _ _ _ _ hq hb, show (9 : ℕ) = 5 + 4 from rfl,
    resultant_add_left_deg _ _ _ _ _ hc, coeff1, lead1, resultant_comm (r2 xx yy), res1,
    lead1, lead0]
  norm_num

private lemma actual : -(f xx).resultant (g yy) 6 9 = elim xx yy := by
  have u : f xx = r1 xx yy := by simp only [f, r1, map_neg, map_one, map_ofNat]; ring
  have v : g yy = r0 xx yy := by simp only [g, r0, map_neg, map_one, map_ofNat]; ring
  rw [u, v, resultant_comm, res0]; simp only [lead0, one_pow, one_mul, lead7, elim]; ring

private abbrev J :=
  Fin 17

private abbrev Pair :=
  ℕ × ℕ

private def exp : J → Pair :=
  ![(9, 0), (8, 0), (7, 1), (6, 2), (6, 1), (5, 2), (4, 3), (4, 2), (3, 4), (3, 3),
    (3, 2), (2, 4), (2, 3), (1, 5), (1, 4), (1, 3), (0, 6)]

private def coef : J → ℤ :=
  ![1, 4, 494, -3, 1978, 61214, 3092, -152685, 3, 1410966, -1594323, -64431, 18672606,
    510, 516132, 51018336, -1]

private def coord (v : Pair) : ℚ × ℚ :=
  ((v.1 : ℕ), (v.2 : ℕ))

private noncomputable def terms (K : Type*) [CommRing K] : (K[X])[X] :=
  ∑ j : J, C (monomial (exp j).1 (coef j : K)) * X ^ (exp j).2

private lemma integral : terms ℤ = elim xx yy := by
  simp [terms, Fin.sum_univ_succ, exp, coef, elim, xx, yy, ← C_mul_X_pow_eq_monomial]
  ring

private lemma coeffTerm {K : Type*} [CommRing K] (a b : ℕ) :
    ((terms K).coeff b).coeff a = ∑ j : J, if exp j = (a, b) then (coef j : K) else 0 := by
  unfold terms; rw [finsetSum_coeff, finsetSum_coeff]; apply sum_congr rfl; intro j _
  rw [coeff_C_mul, coeff_X_pow]; by_cases i : (exp j).2 = b
  · subst b; by_cases h : (exp j).1 = a
    · subst a; simp [coeff_monomial]
    · simp [h, Ne.symm h, Prod.ext_iff, coeff_monomial]
  · simp [i, Ne.symm i, Prod.ext_iff]

private def live (p : ℕ) : Finset J :=
  univ.filter fun j => ¬p ∣ (coef j).natAbs

private def support (p : ℕ) : Finset Pair :=
  (live p).image exp

private lemma exInj : Function.Injective exp := by decide +kernel

private lemma hit {K : Type*} [CommRing K] [Nontrivial K] (p : ℕ) [CharP K p] (a b : ℕ) :
    ((terms K).coeff b).coeff a ≠ 0 ↔ (a, b) ∈ support p := by
  rw [coeffTerm]; by_cases h : ∃ j : J, exp j = (a, b)
  · obtain ⟨j, e⟩ := h; rw [← e, Finset.sum_eq_single j]
    · simp only [e, ite_true]; rw [← e]
      simp only [support, mem_image, live, mem_filter, mem_univ, true_and, exInj.eq_iff,
        exists_eq_right]
      rw [ne_eq, CharP.intCast_eq_zero_iff K p, Int.natCast_dvd]
    · intro k _ hk; rw [ite_eq_right (fun h => hk (exInj h))]
    · simp
  · simp only [not_exists] at h; simp [h, support, mem_image]

private def kind (n : ℕ) : Fin 3 :=
  if n = 2 then 1 else if n = 3 then 2 else 0

private def sz : Fin 3 → ℕ :=
  ![5, 3, 4]

private def vertex (k : Fin 3) (j : ℕ) : Pair :=
  (![#[(0, 6), (1, 3), (3, 2), (8, 0), (9, 0)], #[(0, 6), (3, 2), (9, 0)],
          #[(0, 6), (6, 1), (8, 0), (9, 0)]]
        k).getD
    j (0, 0)

private def verts (k : Fin 3) : Finset Pair :=
  univ.image (fun j : Fin (sz k) => vertex k j.val)

private def full (k : Fin 3) : Finset J :=
  live (![0, 2, 3] k)

private def den (k : Fin 3) (j : J) : ℕ :=
  (![#[6, 14, 6, 6, 14, 14, 14, 14, 6, 14, 5, 14, 5, 14, 5, 5, 5],
          #[18, 1, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 1, 18, 1, 1, 18],
          #[6, 4, 6, 6, 4, 4, 4, 1, 6, 1, 1, 1, 1, 1, 1, 1, 4]]
        k).getD
    j.val 1

private def wts (k : Fin 3) (j : J) (l : Fin (sz k)) : ℕ :=
  ((((![#[#[0, 0, 0, 0, 6], #[0, 0, 0, 14, 0], #[1, 0, 0, 3, 2], #[2, 0, 0, 0, 4],
                #[1, 0, 4, 9, 0], #[4, 0, 2, 8, 0], #[7, 0, 0, 7, 0], #[2, 0, 8, 4, 0],
                #[4, 0, 0, 0, 2], #[5, 0, 6, 3, 0], #[0, 0, 5, 0, 0], #[8, 0, 4, 2, 0],
                #[1, 1, 3, 0, 0], #[11, 0, 2, 1, 0], #[2, 2, 1, 0, 0], #[0, 5, 0, 0, 0],
                #[5, 0, 0, 0, 0]],
              #[#[0, 0, 18], #[0, 0, 0], #[2, 3, 13], #[6, 0, 12], #[0, 9, 9], #[4, 6, 8],
                #[8, 3, 7], #[2, 12, 4], #[12, 0, 6], #[6, 9, 3], #[0, 18, 0],
                #[10, 6, 2], #[0, 0, 0], #[14, 3, 1], #[0, 0, 0], #[0, 0, 0],
                #[18, 0, 0]],
              #[#[0, 0, 0, 6], #[0, 0, 4, 0], #[1, 0, 3, 2], #[2, 0, 0, 4], #[0, 4, 0, 0],
                #[1, 2, 1, 0], #[2, 0, 2, 0], #[0, 0, 0, 0], #[4, 0, 0, 2], #[0, 0, 0, 0],
                #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0],
                #[0, 0, 0, 0], #[4, 0, 0, 0]]]
            k).getD
        j.val #[]).getD
    l.val 0))

private def weight (k : Fin 3) (j : J) (l : Fin (sz k)) : ℚ :=
  (wts k j l : ℚ) / (den k j : ℚ)

private def normal (k : Fin 3) (j : Fin (sz k)) : ℤ × ℤ :=
  (![#[(3, 8), (-4, -3), (-3, -7), (-2, -6), (6, 8)], #[(2, 6), (-6, -9), (4, 3)],
          #[(1, 3), (-6, -8), (-1, -3), (6, 8)]]
        k).getD
    j.val (0, 0)

private def lin (v : ℤ × ℤ) (u : Pair) : ℤ :=
  v.1 * (u.1 : ℤ) + v.2 * (u.2 : ℤ)

private def area (k : Fin 3) : ℤ :=
  ∑ j : Fin (sz k),
    let a := vertex k j.val
    let b := vertex k ((j.val + 1) % sz k)
    (a.1 : ℤ) * b.2 - (a.2 : ℤ) * b.1

private def exceptional : Finset ℕ :=
  { 2, 3, 5, 13, 17, 19, 23, 29, 43, 53, 59, 127, 241, 773, 1423, 7159 }

private def total (p : ℕ) : ℕ :=
  if p = 2 ∨ p = 3 then 7
  else
    if p ∈ ({ 5, 13, 17, 29 } : Finset ℕ) then 15 else if p ∈ exceptional then 16 else 17

private lemma control (p : ℕ) (hp : p = 0 ∨ p.Prime) :
    (support p).card = total p ∧ live p ⊆ full (kind p) ∧ verts (kind p) ⊆ support p := by
  have no : ∀ j : J, (coef j).natAbs.primeFactors ⊆ exceptional := by decide +kernel
  rcases hp with rfl | hp
  · decide +kernel
  by_cases h : p ∈ exceptional
  · simp only [exceptional, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;>
      decide +kernel
  · have e : live p = univ := by
      ext j
      simp only [live, mem_filter, mem_univ, true_and, iff_true]; intro hd
      exact
        h
          (no j
            (Nat.mem_primeFactors.mpr
              ⟨hp, hd, (by decide +kernel : ∀ j : J, (coef j).natAbs ≠ 0) j⟩))
    have n2 : p ≠ 2 := fun eq => h (eq ▸ (by decide : 2 ∈ exceptional))
    have n3 : p ≠ 3 := fun eq => h (eq ▸ (by decide : 3 ∈ exceptional))
    have n4 : p ∉ ({ 5, 13, 17, 29 } : Finset ℕ) := fun t =>
      h ((by decide : ({ 5, 13, 17, 29 } : Finset ℕ) ⊆ exceptional) t)
    rw [show support p = univ.image exp by
    rw [support, e], e]
    simp only [total, kind, n2, n3, h, n4, false_or, ↓reduceIte]; decide +kernel

private def cert (k : Fin 3) : Prop :=
  (∀ j ∈ full k,
      (∑ l, weight k j l) = 1 ∧
        ∑ l, weight k j l • coord (vertex k l.val) = coord (exp j)) ∧
    (∀ j : Fin (sz k),
        ∀ l ∈ full k,
          exp l ≠ vertex k j.val →
            lin (normal k j) (exp l) < lin (normal k j) (vertex k j.val)) ∧
      area k = (![25, 18, 10] : Fin 3 → ℤ) k

private instance instEliminantHullCheck (k : Fin 3) : Decidable (cert k) := by
  unfold cert; infer_instance

private lemma certs : ∀ k : Fin 3, cert k := by decide +kernel

private lemma hull (p : ℕ) (hp : p = 0 ∨ p.Prime) :
    convexHull ℚ (coord '' (support p : Set Pair)) =
      convexHull ℚ (coord '' (verts (kind p) : Set Pair)) := by
  let k := kind p; have h := control p hp; apply le_antisymm
  · apply convexHull_min _ (convex_convexHull ..); rintro _ ⟨a, ha, rfl⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha; have w := (certs k).1 j (h.2.1 hj)
    rw [← w.2]
    apply (convex_convexHull ..).sum_mem (fun j _ => by unfold weight; positivity) w.1
    intro j _; apply subset_convexHull _ _
    exact ⟨_, mem_image_of_mem _ (mem_univ j), rfl⟩
  · exact
      convexHull_mono (Set.image_mono (show (verts k : Set Pair) ⊆ support p from h.2.2))

private lemma onCurve {R : Type*} [CommRing R] (t : R) :
    elim (t ^ 2 * (t - 1) * (t - 3) ^ 3) (t ^ 5 * (t - 1) ^ 2 * (t - 2) * (t - 3)) = 0 :=
  by unfold elim; ring

private lemma charPoly {K : Type*} [CommRing K] :
    terms K = (((terms ℤ).map (Polynomial.mapRingHom (Int.castRingHom K)))) := by
  simp only [terms, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.coe_mapRingHom,
    Polynomial.map_monomial, Int.cast_id]
  rfl

private lemma extrema (n : ℕ) (hp : n = 0 ∨ n.Prime) :
    let k := kind n
    ∀ a ∈ verts k, ∃ v : ℤ × ℤ, ∀ z ∈ support n, z ≠ a → lin v z < lin v a := by
  intro k a ha; obtain ⟨j, _, rfl⟩ := mem_image.mp ha; refine ⟨normal k j, ?_⟩
  rintro z hz ne; obtain ⟨l, hl, rfl⟩ := mem_image.mp hz
  exact (certs k).2.1 j l ((control n hp).2.1 hl) ne

private def mids : Finset ℕ :=
  { 5, 13, 17, 29 }

private def lows : Finset ℕ :=
  { 19, 23, 43, 53, 59, 127, 241, 773, 1423, 7159 }

private lemma tot (n : ℕ) :
    total n =
      (if n = 2 ∨ n = 3 then 7
      else if n ∈ mids then 15 else if n ∈ lows then 16 else 17) := by
  have e : exceptional = { 2, 3 } ∪ mids ∪ lows := by decide +kernel
  unfold total; by_cases h : n = 2 ∨ n = 3
  · simp only [h, ↓reduceIte]
  · rw [ite_eq_right h, ite_eq_right h]
    change (if n ∈ mids then 15 else if n ∈ exceptional then 16 else 17) = _
    by_cases m : n ∈ mids
    · simp only [m, ↓reduceIte]
    · rw [ite_eq_right m, ite_eq_right m, e]
      simp only [mem_union, mem_insert, mem_singleton, h, m, false_or]

private def vertices (p : ℕ) : Finset Pair :=
  if p = 2 then {(0, 6), (3, 2), (9, 0)}
  else
    if p = 3 then {(0, 6), (6, 1), (8, 0), (9, 0)}
    else {(0, 6), (1, 3), (3, 2), (8, 0), (9, 0)}

private lemma vertsEq (n : ℕ) : vertices n = verts (kind n) := by
  by_cases h2 : n = 2 <;> by_cases h3 : n = 3 <;>
      simp only [vertices, kind, h2, h3, ↓reduceIte] <;>
    decide +kernel

private lemma polygonResult {K : Type*} [CommRing K] [Nontrivial K] (n : ℕ) [CharP K n]
    (hn : n = 0 ∨ n.Prime) :
    ∃ S : Finset Pair,
      (∀ a b : ℕ, (a, b) ∈ S ↔ ((terms K).coeff b).coeff a ≠ 0) ∧
        S.card =
            (if n = 2 ∨ n = 3 then 7
            else if n ∈ mids then 15 else if n ∈ lows then 16 else 17) ∧
          convexHull ℚ (coord '' (S : Set Pair)) =
              convexHull ℚ (coord '' (vertices n : Set Pair)) ∧
            vertices n ⊆ S ∧
              ∀ a ∈ vertices n, ∃ v : ℤ × ℤ, ∀ z ∈ S, z ≠ a → lin v z < lin v a := by
  rw [vertsEq]
  exact
    ⟨support n, fun a b => (hit (K := K) n a b).symm, (control n hn).1.trans (tot n),
      hull n hn, (control n hn).2.2, extrema n hn⟩

private lemma orderedArea (n : ℕ) :
    let V := vertices n
    ∃ (m : ℕ) (v : Fin m → Pair), univ.image v = V ∧
      (∑ j : Fin m, let a := v j;
        let b := v ⟨(j.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩;
        (a.1 : ℤ) * b.2 - (a.2 : ℤ) * b.1) = (if n = 2 then 18 else if n = 3 then 10 else 25) := by
  refine ⟨sz (kind n), fun j => vertex (kind n) j.val, (vertsEq n).symm, ?_⟩
  change area (kind n) = _; rw [(certs _).2.2]; unfold kind
  split_ifs <;> rfl

/-- **Exceptional prime reductions of a tropical plane eliminant.**
Set $f(t)=t^2(t-1)(t-3)^3$ and $g(t)=t^5(t-1)^2(t-2)(t-3)$. Normalize the
integral resultant of $f(t)-X$ and $g(t)-Y$ to have coefficient one at $X^9$.
It has 17 terms and vanishes on the parametrized curve. Its Newton polygon
has vertices at the exponents of $Y^6,XY^3,X^3Y^2,X^8,X^9$, with doubled area 25.

Only two and three shrink the polygon. In characteristic two the vertices come
from $Y^6,X^3Y^2,X^9$, with doubled area 18; in characteristic three they come
from $Y^6,X^6Y,X^8,X^9$, with doubled area 10. Seven terms remain in each case.
There are 15 terms at $5,13,17,29$ and 16 at $19,23,43,53,59,127,241,773,1423,7159$.
Every other prime retains all 17 terms. Losing a monomial need not change the
polygon. These statements concern the reduction of the integral resultant,
not whether it is a reduced equation for the image after specialization.

Source: Bernd Sturmfels, course notes by Silvia Adduci,
[Discriminants, resultants, and their tropicalization](https://swc-math.github.io/aws/2006/06SturmfelsLN.pdf#page=32),
§5.3, example, p. 32. The parametrization is from the lecture. The prime support,
vertices and areas are derived here. -/
public theorem exceptional_prime_reductions_of_the_degree_nine_tropical_plane_eliminant :
    let A := (ℤ[X])[X]
    let x : A := C (X : ℤ[X])
    let y : A := X
    let f : A[X] := X ^ 2 * (X - 1) * (X - 3) ^ 3 - C x
    let g : A[X] := X ^ 5 * (X - 1) ^ 2 * (X - 2) * (X - 3) - C y
    let H := -f.resultant g 6 9
    let mapPt (u : ℕ × ℕ) : ℚ × ℚ := ((u.1 : ℕ), (u.2 : ℕ))
    let V (p : ℕ) : Finset (ℕ × ℕ) :=
      if p = 2 then {(0, 6), (3, 2), (9, 0)}
      else
        if p = 3 then {(0, 6), (6, 1), (8, 0), (9, 0)}
        else {(0, 6), (1, 3), (3, 2), (8, 0), (9, 0)}
    (H.coeff 0).coeff 9 = 1 ∧
      (∀ n : ℕ, ∃ (m : ℕ) (v : Fin m → ℕ × ℕ), univ.image v = V n ∧
        (∑ j : Fin m, let a := v j;
        let b := v ⟨(j.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩;
          (a.1 : ℤ) * b.2 - (a.2 : ℤ) * b.1) = (if n = 2 then 18 else if n = 3 then 10 else 25)) ∧
    (∀ t : ℤ,
        ((H.eval (C (t ^ 5 * (t - 1) ^ 2 * (t - 2) * (t - 3)) : ℤ[X])).eval
            (t ^ 2 * (t - 1) * (t - 3) ^ 3)) =
          0) ∧
      ∀ (n : ℕ),
        (n = 0 ∨ n.Prime) →
          ∀ (K : Type*) [CommRing K] [Nontrivial K] [CharP K n],
            let h := H.map (Polynomial.mapRingHom (Int.castRingHom K))
            ∃ S : Finset (ℕ × ℕ),
              (∀ a b : ℕ, (a, b) ∈ S ↔ (h.coeff b).coeff a ≠ 0) ∧
                S.card =
                    (if n = 2 ∨ n = 3 then 7
                    else
                      if n ∈ ({ 5, 13, 17, 29 } : Finset ℕ) then 15
                      else
                        if
                            n ∈
                              ({ 19, 23, 43, 53, 59, 127, 241, 773, 1423, 7159 } :
                                Finset ℕ) then
                          16
                        else 17) ∧
                  convexHull ℚ (mapPt '' (S : Set (ℕ × ℕ))) =
                      convexHull ℚ (mapPt '' (V n : Set (ℕ × ℕ))) ∧
                    V n ⊆ S ∧
                      ∀ a ∈ V n,
                        ∃ v : ℤ × ℤ,
                          ∀ z ∈ S,
                            z ≠ a →
                              v.1 * (z.1 : ℤ) + v.2 * (z.2 : ℤ) <
                                v.1 * (a.1 : ℤ) + v.2 * (a.2 : ℤ) := by
  intro A x y f g H mapPt V; have hH : H = terms ℤ := actual.trans integral.symm
  refine ⟨?_, orderedArea, ?_⟩
  · rw [hH, coeffTerm]
    exact (by decide +kernel : (∑ j : J, if exp j = (9,0) then coef j else 0) = 1)
  constructor
  · intro t; rw [show H = elim xx yy from actual]
    simp only [elim, xx, yy, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
      eval_ofNat]
    exact onCurve t
  · intro n hn K _ _ _ h
    have he : h = terms K := by change H.map _ = _; rw [hH, ← charPoly]
    change
      ∃ S : Finset Pair,
        (∀ a b : ℕ, (a, b) ∈ S ↔ (h.coeff b).coeff a ≠ 0) ∧
          S.card =
              (if n = 2 ∨ n = 3 then 7
              else if n ∈ mids then 15 else if n ∈ lows then 16 else 17) ∧
            convexHull ℚ (coord '' (S : Set Pair)) =
                convexHull ℚ (coord '' (vertices n : Set Pair)) ∧
              vertices n ⊆ S ∧
                ∀ a ∈ vertices n, ∃ v : ℤ × ℤ, ∀ z ∈ S, z ≠ a → lin v z < lin v a
    rw [he]; exact polygonResult n hn


end TropicalEliminantPrimeSupports
