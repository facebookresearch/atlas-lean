/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Pi
import Mathlib.Tactic

/-!
# Maximal transverse graph families at two ternary levels
-/
namespace TransverseGraphFamilies
open Finset Matrix
private abbrev K :=
  ZMod 3

private abbrev T (R : Type*) :=
  R × R × R

private abbrev I :=
  Fin 90

private def good {R : Type*} [CommRing R] (a b : T R) : Prop :=
  IsUnit ((a.1 - b.1) * (a.2.2 - b.2.2) - (a.2.1 - b.2.1) ^ 2)

private def rel (a b : T K) : Prop :=
  (a.1 - b.1) * (a.2.2 - b.2.2) - (a.2.1 - b.2.1) ^ 2 ≠ 0

private instance instGraphRel (a b : T K) : Decidable (rel a b) := by
  unfold rel
  infer_instance

private def clique {X : Type*} (R : X → X → Prop) (S : Finset X) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → R a b

private def maximal {X : Type*} (R : X → X → Prop) (S : Finset X) : Prop :=
  clique R S ∧ ∀ T : Finset X, clique R T → S ⊆ T → T = S

private def pt (j : ℕ) : T K :=
  ((j / 9 : ℕ), (j / 3 % 3 : ℕ), (j % 3 : ℕ))

private def loc (a : T K) : ℕ :=
  a.1.val * 9 + a.2.1.val * 3 + a.2.2.val

private def family (i : I) : Finset (T K) :=
  ((#[[0, 3, 7, 15], [0, 3, 7, 17, 19, 22, 24], [0, 3, 8, 11, 14, 15, 25],
              [0, 3, 6, 11, 14, 17, 19, 22, 25], [0, 3, 8, 24], [0, 4, 6, 12],
              [0, 4, 6, 14, 19, 21, 25], [0, 5, 6, 11, 12, 17, 22], [0, 5, 6, 21],
              [0, 4, 7, 10, 12, 15, 20], [0, 4, 8, 10, 14, 15, 20, 21, 25],
              [0, 5, 8, 10, 20, 21, 24], [0, 5, 7, 10, 12, 17, 20, 22, 24],
              [0, 10, 14, 17, 20, 22, 25], [0, 5, 8, 11], [0, 11, 12, 15], [0, 4, 7, 19],
              [0, 19, 21, 24], [1, 4, 8, 16], [1, 4, 8, 15, 20, 23, 25],
              [1, 4, 6, 9, 12, 16, 26], [1, 4, 7, 9, 12, 15, 20, 23, 26], [1, 4, 6, 25],
              [1, 5, 7, 13], [1, 5, 7, 12, 20, 22, 26], [1, 3, 7, 9, 13, 15, 23],
              [1, 3, 7, 22], [1, 3, 6, 9], [1, 9, 13, 16], [1, 3, 6, 11, 18, 22, 25],
              [1, 3, 8, 11, 13, 15, 18, 23, 25], [1, 5, 6, 11, 12, 16, 18, 22, 26],
              [1, 5, 8, 11, 13, 16, 18], [1, 11, 12, 15, 18, 23, 26], [1, 5, 8, 20],
              [1, 20, 22, 25], [2, 5, 6, 16, 18, 21, 26], [2, 5, 6, 17],
              [2, 5, 7, 10, 13, 17, 24], [2, 5, 8, 10, 13, 16, 18, 21, 24], [2, 5, 7, 26],
              [2, 3, 8, 14], [2, 3, 8, 13, 18, 23, 24], [2, 4, 8, 10, 14, 16, 21],
              [2, 4, 8, 23], [2, 3, 6, 9, 14, 17, 19], [2, 3, 7, 9, 13, 17, 19, 23, 24],
              [2, 4, 7, 9, 19, 23, 26], [2, 4, 6, 9, 14, 16, 19, 21, 26],
              [2, 9, 13, 16, 19, 21, 24], [2, 4, 7, 10], [2, 10, 14, 17], [2, 3, 6, 18],
              [2, 18, 23, 26], [6, 9, 12, 17], [7, 9, 12, 17, 20, 23, 24],
              [9, 12, 16, 24], [3, 9, 14, 15], [4, 9, 14, 15, 20, 21, 26],
              [9, 13, 15, 21], [9, 14, 17, 20], [9, 20, 21, 24],
              [3, 11, 13, 17, 19, 23, 25], [5, 11, 13, 17], [11, 13, 16, 19],
              [7, 10, 13, 15], [8, 10, 13, 15, 18, 21, 25], [10, 13, 17, 25],
              [13, 19, 21, 25], [8, 11, 14, 16], [6, 11, 14, 16, 19, 22, 26],
              [4, 10, 12, 16], [5, 10, 12, 16, 18, 22, 24], [10, 14, 16, 22],
              [16, 19, 22, 24], [10, 12, 15, 18], [10, 18, 22, 25], [15, 18, 21, 26],
              [6, 18, 21, 25], [12, 18, 23, 24], [3, 18, 22, 24], [11, 12, 17, 23],
              [17, 20, 23, 25], [11, 19, 23, 26], [4, 19, 23, 25], [8, 20, 23, 24],
              [11, 14, 15, 26], [14, 20, 22, 26], [7, 19, 22, 26], [5, 20, 21, 26]].getD
          i.val []).map
      pt).toFinset

private def H : Finset (Finset (T K)) :=
  univ.image family

private def extension (i : I) (a : T K) : I :=
  Fin.ofNat 90
    ((((#[#[0, 25, 46, 0, 9, 12, 3, 0, 2, 25, 9, 2, 9, 25, 2, 0, 18, 1, 30, 1, 9, 10, 1,
                25, 1, 2, 21],
              #[1, 26, 46, 1, 16, 12, 3, 1, 4, 46, 12, 3, 12, 46, 3, 0, 74, 1, 80, 1, 12,
                17, 1, 46, 1, 3, 88],
              #[2, 30, 41, 2, 10, 14, 3, 0, 2, 57, 10, 2, 15, 30, 2, 2, 69, 3, 30, 3, 10,
                10, 3, 30, 4, 2, 86],
              #[3, 29, 45, 3, 6, 7, 3, 1, 2, 45, 13, 3, 7, 62, 3, 2, 70, 3, 29, 3, 13, 6,
                3, 62, 1, 3, 70],
              #[4, 30, 42, 4, 10, 11, 3, 1, 4, 46, 11, 2, 12, 42, 2, 2, 39, 1, 42, 1, 11,
                11, 1, 42, 4, 2, 20],
              #[5, 20, 48, 3, 5, 7, 5, 9, 10, 20, 9, 7, 5, 23, 6, 9, 20, 7, 31, 6, 9, 6,
                7, 21, 12, 6, 20],
              #[6, 22, 48, 3, 6, 8, 6, 16, 10, 48, 10, 3, 5, 68, 6, 10, 48, 3, 78, 6, 10,
                6, 3, 84, 17, 6, 48],
              #[7, 31, 37, 3, 5, 7, 7, 12, 14, 54, 12, 7, 7, 63, 3, 15, 31, 7, 31, 3, 12,
                8, 7, 81, 12, 3, 31],
              #[8, 31, 36, 3, 6, 8, 8, 12, 11, 48, 11, 7, 7, 39, 6, 10, 36, 7, 36, 6, 11,
                8, 7, 19, 11, 6, 36],
              #[9, 21, 50, 0, 9, 12, 5, 9, 10, 21, 9, 15, 9, 65, 10, 9, 71, 12, 75, 16, 9,
                10, 12, 21, 12, 10, 21],
              #[10, 19, 43, 2, 10, 11, 6, 9, 10, 58, 10, 2, 9, 66, 10, 10, 43, 13, 66, 6,
                10, 10, 13, 19, 11, 10, 58],
              #[11, 34, 39, 4, 10, 11, 8, 12, 11, 61, 11, 14, 12, 39, 10, 10, 39, 12, 39,
                17, 11, 11, 12, 85, 11, 10, 89],
              #[12, 24, 38, 1, 9, 12, 7, 12, 11, 55, 12, 7, 12, 38, 13, 9, 72, 12, 72, 1,
                12, 11, 12, 55, 12, 13, 24],
              #[13, 35, 51, 3, 10, 12, 3, 12, 10, 60, 13, 3, 12, 67, 13, 10, 73, 13, 76,
                3, 13, 10, 13, 82, 12, 13, 87],
              #[14, 32, 39, 2, 10, 14, 7, 12, 14, 20, 11, 14, 7, 32, 2, 2, 32, 7, 32, 3,
                11, 11, 7, 30, 11, 2, 31],
              #[15, 33, 36, 2, 9, 7, 7, 9, 2, 21, 9, 15, 15, 30, 2, 15, 31, 7, 33, 3, 9,
                10, 7, 33, 12, 2, 33],
              #[16, 21, 47, 1, 16, 12, 6, 16, 10, 47, 9, 3, 9, 46, 6, 9, 48, 1, 29, 16, 9,
                6, 1, 47, 1, 6, 47],
              #[17, 18, 49, 1, 6, 11, 6, 1, 11, 49, 11, 3, 12, 49, 6, 10, 49, 1, 39, 17,
                11, 17, 1, 46, 17, 6, 48],
              #[10, 18, 43, 30, 18, 32, 20, 21, 18, 20, 43, 32, 20, 32, 43, 19, 18, 1, 32,
                48, 19, 43, 31, 19, 39, 19, 20],
              #[10, 19, 44, 30, 19, 34, 22, 21, 19, 21, 10, 30, 21, 30, 10, 19, 18, 82,
                30, 84, 19, 10, 35, 19, 85, 19, 21],
              #[5, 20, 48, 27, 20, 31, 20, 21, 18, 20, 71, 31, 20, 28, 48, 21, 20, 54, 31,
                48, 21, 48, 31, 21, 56, 22, 20],
              #[9, 21, 47, 25, 21, 24, 20, 21, 19, 21, 9, 33, 21, 25, 58, 21, 20, 55, 33,
                47, 21, 58, 24, 21, 55, 19, 21],
              #[6, 22, 48, 29, 22, 31, 22, 21, 19, 20, 10, 29, 20, 30, 6, 19, 20, 3, 29,
                6, 19, 6, 29, 19, 1, 22, 20],
              #[12, 23, 38, 25, 21, 23, 31, 23, 32, 25, 38, 32, 24, 23, 2, 25, 32, 38, 32,
                46, 24, 39, 24, 25, 38, 30, 24],
              #[12, 24, 40, 26, 21, 24, 31, 24, 34, 21, 12, 31, 24, 23, 87, 21, 31, 12,
                31, 88, 24, 89, 24, 21, 12, 35, 24],
              #[0, 25, 46, 25, 21, 23, 27, 25, 30, 25, 65, 30, 21, 25, 57, 25, 28, 46, 30,
                46, 21, 59, 26, 25, 46, 30, 21],
              #[1, 26, 46, 26, 21, 24, 29, 26, 30, 25, 12, 29, 24, 25, 3, 25, 31, 1, 29,
                1, 24, 6, 26, 25, 1, 29, 24],
              #[3, 27, 45, 27, 20, 31, 27, 25, 30, 27, 9, 29, 20, 25, 45, 25, 20, 45, 29,
                45, 21, 48, 29, 25, 46, 29, 20],
              #[0, 28, 49, 25, 20, 32, 20, 25, 32, 28, 39, 32, 20, 28, 48, 25, 28, 46, 32,
                49, 21, 49, 31, 25, 49, 30, 20],
              #[3, 29, 52, 29, 22, 31, 29, 26, 30, 27, 76, 29, 31, 30, 3, 30, 31, 3, 29,
                3, 35, 78, 29, 30, 80, 29, 31],
              #[2, 30, 42, 30, 19, 32, 29, 25, 30, 25, 66, 30, 33, 30, 2, 30, 32, 62, 30,
                62, 19, 66, 29, 30, 42, 30, 33],
              #[7, 31, 36, 29, 20, 31, 31, 24, 32, 20, 72, 31, 31, 32, 70, 33, 31, 7, 31,
                70, 24, 36, 31, 33, 72, 29, 31],
              #[14, 32, 39, 30, 18, 32, 31, 23, 32, 28, 39, 32, 31, 32, 69, 30, 32, 63,
                32, 64, 34, 39, 31, 30, 39, 30, 31],
              #[15, 33, 53, 30, 21, 31, 31, 21, 30, 21, 75, 33, 33, 30, 86, 33, 31, 81,
                33, 83, 21, 77, 31, 33, 79, 30, 33],
              #[11, 34, 39, 30, 19, 34, 31, 24, 34, 21, 11, 32, 24, 32, 10, 19, 32, 12,
                32, 1, 34, 11, 24, 19, 11, 19, 24],
              #[13, 35, 36, 29, 19, 24, 29, 24, 19, 21, 13, 29, 24, 30, 13, 19, 31, 13,
                29, 3, 35, 10, 35, 19, 12, 35, 24],
              #[8, 31, 36, 52, 48, 36, 36, 40, 39, 48, 39, 31, 31, 39, 48, 77, 36, 37, 36,
                48, 89, 36, 31, 53, 39, 78, 36],
              #[7, 31, 37, 45, 48, 37, 37, 38, 39, 45, 38, 7, 7, 38, 45, 0, 36, 37, 36,
                45, 12, 36, 7, 46, 38, 3, 36],
              #[12, 23, 38, 46, 50, 38, 37, 38, 39, 46, 38, 63, 12, 38, 51, 65, 39, 38,
                39, 46, 12, 39, 12, 46, 38, 67, 40],
              #[11, 32, 39, 42, 43, 39, 36, 38, 39, 49, 39, 32, 72, 39, 43, 66, 39, 38,
                39, 49, 11, 39, 72, 42, 39, 66, 36],
              #[12, 24, 40, 46, 47, 40, 36, 40, 39, 47, 38, 31, 24, 38, 48, 21, 36, 38,
                36, 47, 24, 36, 24, 47, 38, 2, 40],
              #[2, 30, 41, 41, 43, 39, 45, 46, 41, 45, 43, 2, 5, 42, 41, 2, 43, 45, 42,
                45, 10, 43, 3, 42, 42, 2, 48],
              #[4, 30, 42, 42, 44, 39, 52, 46, 42, 46, 39, 30, 79, 42, 41, 30, 39, 46, 42,
                46, 85, 39, 80, 42, 42, 30, 53],
              #[10, 18, 43, 41, 43, 39, 48, 50, 43, 48, 43, 69, 71, 39, 43, 10, 43, 51,
                39, 48, 10, 43, 73, 44, 39, 10, 48],
              #[10, 19, 44, 42, 44, 39, 48, 47, 44, 47, 43, 30, 21, 42, 43, 19, 43, 46,
                42, 47, 19, 43, 1, 44, 42, 19, 47],
              #[3, 27, 45, 45, 48, 37, 45, 46, 41, 45, 51, 3, 54, 46, 45, 57, 48, 45, 52,
                45, 60, 48, 3, 46, 46, 3, 48],
              #[1, 25, 46, 46, 47, 38, 45, 46, 42, 46, 38, 62, 55, 46, 45, 25, 49, 46, 42,
                46, 55, 49, 1, 46, 46, 62, 47],
              #[16, 21, 47, 46, 47, 40, 48, 47, 44, 47, 50, 83, 21, 46, 48, 21, 48, 46,
                53, 47, 21, 48, 88, 47, 46, 84, 47],
              #[6, 20, 48, 45, 48, 36, 48, 47, 43, 48, 43, 70, 20, 49, 48, 58, 48, 45, 36,
                48, 58, 48, 70, 47, 49, 6, 48],
              #[17, 28, 49, 46, 48, 39, 48, 46, 39, 49, 39, 64, 56, 49, 48, 59, 49, 46,
                39, 49, 61, 49, 74, 46, 49, 68, 48],
              #[9, 21, 50, 46, 50, 38, 48, 50, 43, 47, 50, 2, 9, 38, 43, 9, 43, 38, 39,
                47, 9, 43, 12, 47, 38, 10, 47],
              #[13, 18, 51, 45, 43, 38, 45, 38, 43, 45, 51, 3, 12, 38, 51, 10, 43, 51, 39,
                45, 13, 43, 13, 46, 38, 13, 48],
              #[3, 29, 52, 52, 48, 36, 52, 46, 42, 45, 39, 29, 31, 42, 45, 30, 36, 45, 52,
                45, 9, 36, 29, 42, 42, 29, 36],
              #[0, 33, 53, 42, 47, 36, 36, 47, 42, 47, 39, 33, 33, 42, 48, 33, 36, 46, 53,
                47, 21, 36, 31, 53, 42, 30, 53],
              #[7, 20, 45, 45, 20, 7, 54, 55, 2, 54, 12, 7, 54, 46, 45, 21, 20, 54, 31,
                45, 55, 48, 7, 55, 55, 3, 20],
              #[12, 21, 46, 46, 21, 12, 54, 55, 85, 55, 12, 81, 55, 46, 60, 21, 56, 55,
                79, 46, 55, 61, 12, 55, 55, 82, 21],
              #[12, 20, 49, 46, 20, 72, 20, 55, 39, 56, 72, 31, 56, 49, 48, 21, 56, 55,
                72, 49, 55, 49, 72, 55, 56, 2, 20],
              #[2, 25, 45, 57, 58, 7, 45, 25, 2, 57, 10, 2, 21, 25, 57, 57, 48, 45, 30,
                45, 58, 58, 3, 25, 46, 2, 58],
              #[10, 21, 48, 57, 58, 89, 48, 21, 10, 58, 10, 86, 21, 59, 58, 58, 48, 60,
                77, 48, 58, 58, 87, 21, 61, 10, 58],
              #[10, 25, 49, 25, 58, 39, 48, 25, 66, 59, 66, 30, 21, 59, 58, 59, 49, 46,
                66, 49, 58, 59, 1, 25, 49, 66, 58],
              #[13, 21, 45, 45, 58, 12, 45, 55, 10, 60, 13, 3, 55, 46, 60, 58, 48, 60, 29,
                45, 60, 58, 13, 55, 55, 13, 58],
              #[11, 21, 49, 46, 58, 11, 48, 55, 11, 61, 11, 2, 55, 49, 58, 58, 49, 55, 39,
                49, 61, 61, 12, 55, 61, 10, 58],
              #[3, 30, 46, 62, 84, 63, 3, 46, 30, 46, 67, 62, 81, 62, 3, 30, 64, 62, 30,
                62, 82, 68, 3, 62, 46, 62, 83],
              #[7, 32, 38, 62, 5, 63, 7, 38, 32, 46, 38, 63, 7, 63, 3, 30, 32, 63, 32, 62,
                12, 39, 7, 62, 38, 62, 31],
              #[3, 32, 49, 62, 48, 32, 70, 46, 32, 49, 39, 64, 31, 64, 70, 30, 64, 62, 32,
                64, 9, 49, 70, 62, 49, 62, 70],
              #[9, 25, 38, 25, 9, 38, 3, 65, 66, 25, 65, 30, 9, 65, 10, 65, 39, 38, 66,
                46, 9, 66, 12, 25, 38, 66, 21],
              #[10, 30, 39, 30, 10, 39, 78, 65, 66, 59, 66, 30, 75, 66, 10, 66, 39, 67,
                66, 68, 10, 66, 76, 30, 39, 66, 77],
              #[13, 30, 38, 62, 10, 38, 3, 38, 66, 46, 67, 62, 12, 67, 13, 66, 39, 67, 66,
                62, 13, 66, 13, 62, 38, 67, 20],
              #[6, 30, 49, 62, 6, 39, 6, 46, 66, 49, 66, 62, 5, 68, 6, 66, 49, 62, 66, 68,
                10, 68, 3, 62, 49, 68, 48],
              #[2, 32, 43, 2, 43, 32, 70, 0, 69, 48, 43, 69, 31, 32, 69, 2, 69, 3, 32, 70,
                10, 43, 70, 30, 39, 2, 70],
              #[3, 31, 48, 3, 48, 31, 70, 88, 69, 48, 73, 70, 31, 64, 70, 86, 70, 3, 31,
                70, 87, 48, 70, 83, 74, 3, 70],
              #[9, 20, 43, 0, 71, 72, 20, 9, 43, 20, 71, 31, 71, 39, 43, 9, 71, 12, 72,
                48, 9, 43, 72, 21, 72, 10, 20],
              #[12, 31, 39, 80, 71, 72, 31, 12, 39, 56, 72, 31, 72, 39, 73, 75, 72, 12,
                72, 74, 12, 39, 72, 79, 72, 76, 31],
              #[13, 31, 43, 3, 43, 72, 70, 12, 43, 48, 73, 70, 72, 39, 73, 10, 73, 13, 72,
                70, 13, 43, 73, 19, 72, 13, 70],
              #[1, 31, 49, 1, 48, 72, 70, 1, 39, 49, 72, 70, 72, 49, 70, 0, 74, 1, 72, 74,
                12, 49, 74, 46, 74, 3, 70],
              #[9, 33, 39, 30, 9, 72, 31, 9, 66, 21, 75, 33, 75, 66, 10, 75, 72, 12, 75,
                1, 9, 66, 72, 33, 72, 66, 33],
              #[13, 29, 39, 29, 10, 72, 29, 12, 66, 20, 76, 29, 72, 66, 13, 66, 72, 13,
                76, 3, 13, 66, 76, 30, 72, 76, 31],
              #[10, 33, 36, 30, 58, 36, 36, 21, 66, 58, 66, 33, 33, 66, 58, 77, 36, 1, 77,
                48, 58, 77, 31, 33, 39, 66, 77],
              #[6, 29, 36, 29, 6, 36, 78, 0, 66, 48, 66, 29, 31, 66, 6, 66, 36, 3, 78, 6,
                10, 78, 29, 30, 39, 78, 36],
              #[12, 33, 42, 42, 21, 72, 31, 55, 42, 55, 72, 33, 79, 42, 2, 33, 72, 55, 79,
                46, 55, 39, 72, 79, 79, 30, 33],
              #[1, 29, 42, 80, 5, 72, 29, 1, 42, 46, 72, 29, 72, 42, 3, 30, 72, 1, 80, 1,
                12, 39, 80, 42, 80, 29, 31],
              #[7, 33, 46, 62, 21, 7, 7, 55, 30, 55, 12, 81, 81, 62, 3, 33, 31, 81, 33,
                62, 55, 6, 7, 81, 55, 62, 33],
              #[13, 19, 46, 62, 19, 12, 3, 55, 19, 55, 13, 62, 55, 62, 13, 19, 18, 82, 30,
                62, 82, 10, 13, 82, 55, 82, 21],
              #[3, 33, 47, 62, 47, 31, 70, 47, 30, 47, 9, 83, 33, 62, 70, 33, 70, 62, 33,
                83, 21, 48, 70, 83, 46, 62, 83],
              #[6, 19, 47, 62, 84, 7, 6, 47, 19, 47, 10, 62, 21, 62, 6, 19, 48, 62, 30,
                84, 19, 6, 3, 84, 46, 84, 47],
              #[11, 19, 42, 42, 19, 11, 3, 55, 85, 55, 11, 30, 55, 42, 10, 19, 39, 55, 42,
                46, 85, 11, 12, 85, 85, 19, 21],
              #[2, 33, 48, 2, 58, 31, 70, 21, 2, 58, 10, 86, 33, 30, 86, 86, 70, 3, 33,
                70, 58, 58, 70, 33, 1, 2, 86],
              #[13, 24, 48, 3, 58, 24, 70, 24, 10, 58, 13, 70, 24, 23, 87, 58, 70, 13, 31,
                70, 87, 58, 87, 21, 12, 13, 87],
              #[1, 24, 47, 1, 47, 24, 70, 88, 2, 47, 12, 70, 24, 46, 70, 21, 70, 1, 31,
                88, 24, 48, 88, 47, 1, 3, 88],
              #[11, 24, 36, 0, 58, 89, 36, 24, 11, 58, 11, 31, 24, 39, 58, 58, 36, 12, 36,
                48, 89, 89, 24, 21, 11, 10, 89]]).getD
          i.val #[]).getD
      (loc a) 0))

private def plane (S : Finset (T K)) : Prop :=
  ∃ a : T K, a ≠ 0 ∧ ∃ d : K, ∀ z ∈ S, a.1 * z.1 + a.2.1 * z.2.1 + a.2.2 * z.2.2 = d

private instance instGraphPlane (S : Finset (T K)) : Decidable (plane S) := by
  unfold plane; infer_instance

private def check (i : I) : Prop :=
  let Z := family i
  clique rel Z ∧
    (∀ a : T K, a ∉ Z → ∃ b ∈ Z, ¬rel a b) ∧
      (∀ a : T K,
          let Q := family (extension i a)
          a ∈ Q ∧ ∀ b ∈ Z, rel a b → b ∈ Q) ∧
        ((Z.card = 9 ↔ plane Z) ∧ (Z.card = 4 ∨ Z.card = 7 ∨ Z.card = 9))

private instance instGraphCheck (i : I) : Decidable (check i) := by
  let Z := family i
  let a : Decidable (clique rel Z) := by unfold clique; infer_instance
  let b : Decidable (∀ x : T K, x ∉ Z → ∃ b ∈ Z, ¬rel x b) := inferInstance
  let c :
    Decidable
      (∀ x : T K,
        x ∈ family (extension i x) ∧ ∀ b ∈ Z, rel x b → b ∈ family (extension i x)) :=
    inferInstance
  let d : Decidable (Z.card = 9 ↔ plane Z) := inferInstance
  unfold check; dsimp only
  exact
    @instDecidableAnd _ _ a
      (@instDecidableAnd _ _ b
        (@instDecidableAnd _ _ c (@instDecidableAnd _ _ d inferInstance)))

private lemma c0 : check 0 := by decide +kernel

private lemma c1 : check 1 := by decide +kernel

private lemma c2 : check 2 := by decide +kernel

private lemma c3 : check 3 := by decide +kernel

private lemma c4 : check 4 := by decide +kernel

private lemma c5 : check 5 := by decide +kernel

private lemma c6 : check 6 := by decide +kernel

private lemma c7 : check 7 := by decide +kernel

private lemma c8 : check 8 := by decide +kernel

private lemma c9 : check 9 := by decide +kernel

private lemma c10 : check 10 := by decide +kernel

private lemma c11 : check 11 := by decide +kernel

private lemma c12 : check 12 := by decide +kernel

private lemma c13 : check 13 := by decide +kernel

private lemma c14 : check 14 := by decide +kernel

private lemma c15 : check 15 := by decide +kernel

private lemma c16 : check 16 := by decide +kernel

private lemma c17 : check 17 := by decide +kernel

private lemma c18 : check 18 := by decide +kernel

private lemma c19 : check 19 := by decide +kernel

private lemma c20 : check 20 := by decide +kernel

private lemma c21 : check 21 := by decide +kernel

private lemma c22 : check 22 := by decide +kernel

private lemma c23 : check 23 := by decide +kernel

private lemma c24 : check 24 := by decide +kernel

private lemma c25 : check 25 := by decide +kernel

private lemma c26 : check 26 := by decide +kernel

private lemma c27 : check 27 := by decide +kernel

private lemma c28 : check 28 := by decide +kernel

private lemma c29 : check 29 := by decide +kernel

private lemma c30 : check 30 := by decide +kernel

private lemma c31 : check 31 := by decide +kernel

private lemma c32 : check 32 := by decide +kernel

private lemma c33 : check 33 := by decide +kernel

private lemma c34 : check 34 := by decide +kernel

private lemma c35 : check 35 := by decide +kernel

private lemma c36 : check 36 := by decide +kernel

private lemma c37 : check 37 := by decide +kernel

private lemma c38 : check 38 := by decide +kernel

private lemma c39 : check 39 := by decide +kernel

private lemma c40 : check 40 := by decide +kernel

private lemma c41 : check 41 := by decide +kernel

private lemma c42 : check 42 := by decide +kernel

private lemma c43 : check 43 := by decide +kernel

private lemma c44 : check 44 := by decide +kernel

private lemma c45 : check 45 := by decide +kernel

private lemma c46 : check 46 := by decide +kernel

private lemma c47 : check 47 := by decide +kernel

private lemma c48 : check 48 := by decide +kernel

private lemma c49 : check 49 := by decide +kernel

private lemma c50 : check 50 := by decide +kernel

private lemma c51 : check 51 := by decide +kernel

private lemma c52 : check 52 := by decide +kernel

private lemma c53 : check 53 := by decide +kernel

private lemma c54 : check 54 := by decide +kernel

private lemma c55 : check 55 := by decide +kernel

private lemma c56 : check 56 := by decide +kernel

private lemma c57 : check 57 := by decide +kernel

private lemma c58 : check 58 := by decide +kernel

private lemma c59 : check 59 := by decide +kernel

private lemma c60 : check 60 := by decide +kernel

private lemma c61 : check 61 := by decide +kernel

private lemma c62 : check 62 := by decide +kernel

private lemma c63 : check 63 := by decide +kernel

private lemma c64 : check 64 := by decide +kernel

private lemma c65 : check 65 := by decide +kernel

private lemma c66 : check 66 := by decide +kernel

private lemma c67 : check 67 := by decide +kernel

private lemma c68 : check 68 := by decide +kernel

private lemma c69 : check 69 := by decide +kernel

private lemma c70 : check 70 := by decide +kernel

private lemma c71 : check 71 := by decide +kernel

private lemma c72 : check 72 := by decide +kernel

private lemma c73 : check 73 := by decide +kernel

private lemma c74 : check 74 := by decide +kernel

private lemma c75 : check 75 := by decide +kernel

private lemma c76 : check 76 := by decide +kernel

private lemma c77 : check 77 := by decide +kernel

private lemma c78 : check 78 := by decide +kernel

private lemma c79 : check 79 := by decide +kernel

private lemma c80 : check 80 := by decide +kernel

private lemma c81 : check 81 := by decide +kernel

private lemma c82 : check 82 := by decide +kernel

private lemma c83 : check 83 := by decide +kernel

private lemma c84 : check 84 := by decide +kernel

private lemma c85 : check 85 := by decide +kernel

private lemma c86 : check 86 := by decide +kernel

private lemma c87 : check 87 := by decide +kernel

private lemma c88 : check 88 := by decide +kernel

private lemma c89 : check 89 := by decide +kernel

private lemma checked (i : I) : check i := by
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · exact c47
  · exact c48
  · exact c49
  · exact c50
  · exact c51
  · exact c52
  · exact c53
  · exact c54
  · exact c55
  · exact c56
  · exact c57
  · exact c58
  · exact c59
  · exact c60
  · exact c61
  · exact c62
  · exact c63
  · exact c64
  · exact c65
  · exact c66
  · exact c67
  · exact c68
  · exact c69
  · exact c70
  · exact c71
  · exact c72
  · exact c73
  · exact c74
  · exact c75
  · exact c76
  · exact c77
  · exact c78
  · exact c79
  · exact c80
  · exact c81
  · exact c82
  · exact c83
  · exact c84
  · exact c85
  · exact c86
  · exact c87
  · exact c88
  · exact c89

private lemma extend (S : Finset (T K)) (h : clique rel S) : ∃ i : I, S ⊆ family i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert x S hx
    ih =>
    have hsub : clique rel S := fun a hA b hB ne =>
      h a (mem_insert_of_mem hA) b (mem_insert_of_mem hB) ne
    obtain ⟨i, hi⟩ := ih hsub; have e := (checked i).2.2.1 x
    refine ⟨extension i x, insert_subset e.1 ?_⟩; intro b hb
    exact
      e.2 b (hi hb)
        (h x (mem_insert_self ..) b (mem_insert_of_mem hb) (fun eq => hx (eq ▸ hb)))

private lemma maxBase (S : Finset (T K)) : S ∈ H ↔ maximal rel S := by
  constructor
  · rintro h; obtain ⟨i, _, rfl⟩ := mem_image.mp h; have c := checked i; refine ⟨c.1, ?_⟩
    intro Q hq sub; apply Subset.antisymm _ sub; intro a ha; by_contra ne
    obtain ⟨b, hb, bad⟩ := c.2.1 a ne
    exact bad (hq _ ha _ (sub hb) (fun e => ne (e ▸ hb)))
  · rintro ⟨h, m⟩; obtain ⟨i, sub⟩ := extend S h
    exact mem_image.mpr ⟨i, mem_univ _, m _ (checked i).1 sub⟩

private def count (k : ℕ) : ℕ :=
  if k = 4 then 54 else if k = 7 then 27 else if k = 9 then 9 else 0

private lemma counts (k : ℕ) : (H.filter (fun S => S.card = k)).card = count k := by
  have h : ∀ i : Fin 10, (H.filter (fun S => S.card = i.val)).card = count i.val := by
    decide +kernel
  by_cases lt : k < 10
  · exact h ⟨k, lt⟩
  · have e : H.filter (fun S => S.card = k) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro S hs
      obtain ⟨hm, hk⟩ := mem_filter.mp hs; obtain ⟨j, _, rfl⟩ := mem_image.mp hm
      have := (checked j).2.2.2.2; omega
    rw [e, card_empty]; unfold count; split_ifs <;> omega

private abbrev K₉ :=
  ZMod 9

private def red : T K₉ → T K := fun v => (v.1.val, v.2.1.val, v.2.2.val)

private def extra (v : T K₉) : T K :=
  ((v.1.val / 3 : ℕ), (v.2.1.val / 3 : ℕ), (v.2.2.val / 3 : ℕ))

private def join (x h : T K) : T K₉ :=
  ((x.1.val + 3 * h.1.val : ℕ), (x.2.1.val + 3 * h.2.1.val : ℕ),
    (x.2.2.val + 3 * h.2.2.val : ℕ))

private lemma rj : ∀ x h, red (join x h) = x ∧ extra (join x h) = h := by decide +kernel

private lemma jr : ∀ a, join (red a) (extra a) = a := by decide +kernel

private lemma redHom (a : T K₉) :
    red a =
      ((ZMod.castHom (by decide : 3 ∣ 9) K) a.1,
        (ZMod.castHom (by decide : 3 ∣ 9) K) a.2.1,
        (ZMod.castHom (by decide : 3 ∣ 9) K) a.2.2) :=
  by rfl

private lemma rel9 (a b : T K₉) : good a b ↔ rel (red a) (red b) := by
  let f := ZMod.castHom (by decide : 3 ∣ 9) K
  have h : ∀ x : K₉, IsUnit x ↔ f x ≠ 0 := by decide +kernel
  unfold good rel; rw [h, redHom, redHom]; simp only [map_sub, map_mul, map_pow]; rfl

private lemma rflNo (a : T K) : ¬rel a a := by simp [rel]

private def upper (S : Finset (T K)) (f : ↥S → T K) : Finset (T K₉) :=
  S.attach.image (fun t => join t.val (f t))

private lemma upperIff (S : Finset (T K)) (f : ↥S → T K) (a : T K₉) :
    a ∈ upper S f ↔ ∃ h : red a ∈ S, extra a = f ⟨red a, h⟩ := by
  constructor
  · rintro h; obtain ⟨i, _, rfl⟩ := mem_image.mp h; have e := rj i.val (f i)
    refine ⟨e.1.symm ▸ i.property, ?_⟩
    exact e.2.trans (congrArg f (Subtype.ext e.1.symm))
  · rintro ⟨h, e⟩; exact mem_image.mpr ⟨⟨red a, h⟩, mem_attach .., e ▸ jr a⟩

private lemma rUpper (S : Finset (T K)) (f : ↥S → T K) : (upper S f).image red = S := by
  ext x; constructor
  · intro h; obtain ⟨a, ha, rfl⟩ := mem_image.mp h; exact ((upperIff ..).mp ha).choose
  · intro h; let j : ↥S := ⟨x, h⟩
    exact mem_image.mpr ⟨join x (f j), mem_image_of_mem _ (mem_attach _ j), (rj ..).1⟩

private lemma subUpper (S : Finset (T K)) (f : ↥S → T K) : Set.InjOn red (upper S f) := by
  intro a ha b hb eq; obtain ⟨pa, ea⟩ := (upperIff ..).mp ha
  obtain ⟨pb, eb⟩ := (upperIff ..).mp hb
  have h : extra a = extra b := ea.trans ((congrArg f (Subtype.ext eq)).trans eb.symm)
  rw [← jr a, ← jr b, eq, h]

private lemma upEq (S : Finset (T K)) (f g : ↥S → T K) (h : upper S f = upper S g) :
    f = g := by
  funext t
  have a := mem_image_of_mem (fun j : ↥S => join j.val (f j)) (mem_attach S t)
  change join t.val (f t) ∈ upper S f at a; rw [h] at a
  obtain ⟨_, e⟩ := (upperIff ..).mp a; have z := rj t.val (f t)
  exact z.2.symm.trans (e.trans (congrArg g (Subtype.ext z.1)))

private lemma allLifts (Q : Finset (T K₉)) (hi : Set.InjOn red Q) :
    ∃ f : ↥(Q.image red) → T K, upper (Q.image red) f = Q := by
  classical let pick (x : ↥(Q.image red)) := Classical.choose (mem_image.mp x.property)
  have spec (x : ↥(Q.image red)) : pick x ∈ Q ∧ red (pick x) = x.val :=
    Classical.choose_spec (mem_image.mp x.property)
  refine ⟨fun x => extra (pick x), ?_⟩; ext a; constructor
  · intro h; obtain ⟨p, e⟩ := (upperIff ..).mp h; let x : ↥(Q.image red) := ⟨red a, p⟩
    have z := spec x
    have eq : a = pick x := by rw [← jr a, ← jr (pick x)]; exact congrArg₂ join z.2.symm e
    exact eq ▸ z.1
  · intro ha; let x : ↥(Q.image red) := ⟨red a, mem_image_of_mem _ ha⟩
    apply (upperIff ..).mpr; refine ⟨x.property, ?_⟩
    exact congrArg extra (hi ha (spec x).1 (spec x).2.symm)

private lemma subHilift (Q : Finset (T K₉)) (h : clique good Q) : Set.InjOn red Q := by
  intro a ha b hb eq; by_contra ne; have same := (rel9 a b).mp (h a ha b hb ne)
  rw [eq] at same; exact rflNo _ same

private lemma reduceCl (Q : Finset (T K₉)) (h : clique good Q) :
    clique rel (Q.image red) := by
  intro x hx y hy ne
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx; obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  exact (rel9 a b).mp (h _ ha _ hb (fun z => ne (congrArg red z)))

private lemma upCl (S : Finset (T K)) (f : ↥S → T K) (h : clique rel S) :
    clique good (upper S f) := by
  intro a ha b hb ne; apply (rel9 a b).mpr
  exact
    h _ ((upperIff ..).mp ha).choose _ ((upperIff ..).mp hb).choose
      (fun z => ne (subUpper S f ha hb z))

private lemma maximalIff (Q : Finset (T K₉)) :
    maximal good Q ↔ clique good Q ∧ maximal rel (Q.image red) := by
  constructor
  · rintro ⟨h, m⟩; refine ⟨h, reduceCl Q h, ?_⟩; intro W hw sub
    apply Subset.antisymm _ sub; intro x hx; by_contra ne
    let z := join x 0; have ez : red z = x := (rj ..).1
    have nz : z ∉ Q := fun hz => ne (ez ▸ mem_image_of_mem red hz)
    have bigger : clique good (insert z Q) := by
      intro a ha b hb nab
      rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
      · exact False.elim (nab rfl)
      · apply (rel9 ..).mpr; rw [ez]
        exact
          hw _ hx _ (sub (mem_image_of_mem _ hb))
            (fun e => ne (e ▸ mem_image_of_mem _ hb))
      · apply (rel9 ..).mpr; rw [ez]
        exact
          hw _ (sub (mem_image_of_mem _ ha)) _ hx
            (fun e => ne (e ▸ mem_image_of_mem _ ha))
      · exact h _ ha _ hb nab
    exact nz ((m _ bigger (subset_insert _ _)) ▸ mem_insert_self z Q)
  · rintro ⟨h, m⟩; refine ⟨h, ?_⟩; intro W hw sub; apply Subset.antisymm _ sub
    intro a ha; have er := m.2 (W.image red) (reduceCl W hw) (image_mono red sub)
    have hr : red a ∈ Q.image red := er ▸ mem_image_of_mem red ha
    obtain ⟨b, hb, e⟩ := mem_image.mp hr; exact (subHilift W hw (sub hb) ha e) ▸ hb

private lemma maxUp (S : Finset (T K)) (f : ↥S → T K) (h : maximal rel S) :
    maximal good (upper S f) :=
  (maximalIff _).mpr ⟨upCl S f h.1, by rw [rUpper]; exact h⟩

private lemma liftCount (S : Finset (T K)) (h : maximal rel S) :
    Nat.card { Q : Finset (T K₉) // maximal good Q ∧ Q.image red = S } = 27 ^ S.card := by
  let eqv : (↥S → T K) ≃ { Q : Finset (T K₉) // maximal good Q ∧ Q.image red = S } :=
    Equiv.ofBijective (fun f => ⟨upper S f, maxUp S f h, rUpper S f⟩) <|
      by
      constructor
      · intro f g e; exact upEq S f g (congrArg Subtype.val e)
      · rintro ⟨Q, hm, rfl⟩; obtain ⟨f, hf⟩ := allLifts Q (subHilift _ hm.1)
        exact ⟨f, Subtype.ext hf⟩
  rw [← Nat.card_congr eqv, Nat.card_fun, Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card (α := K), ZMod.card, Nat.card_eq_fintype_card (α := ↥S),
    Fintype.card_coe]

private lemma planeEq (S : Finset (T K)) (h : S ∈ H) : S.card = 9 ↔ plane S := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp h; exact (checked i).2.2.2.1

private lemma planeSize (u : T K) (d : K) (h : u ≠ 0) :
    (univ.filter (fun z : T K => u.1 * z.1 + u.2.1 * z.2.1 + u.2.2 * z.2.2 = d)).card =
      9 := by
  exact
    (by decide +kernel :
        ∀ u : T K,
          ∀ d : K,
            u ≠ 0 →
              (univ.filter
                    (fun z : T K => u.1 * z.1 + u.2.1 * z.2.1 + u.2.2 * z.2.2 = d)).card =
                9)
      u d h

private lemma fullPlane (S : Finset (T K)) (h : S ∈ H) :
    S.card = 9 ↔
      ∃ u : T K,
        u ≠ 0 ∧
          ∃ d : K,
            S =
              univ.filter
                (fun z : T K => u.1 * z.1 + u.2.1 * z.2.1 + u.2.2 * z.2.2 = d) := by
  constructor
  · intro n; obtain ⟨a, ha, d, e⟩ := (planeEq S h).mp n
    exact
      ⟨a, ha, d,
        Finset.eq_of_subset_of_card_le (fun z hz => mem_filter.mpr ⟨mem_univ _, e z hz⟩)
          (by rw [planeSize a d ha, n])⟩
  · rintro ⟨a, ha, d, rfl⟩; exact planeSize a d ha

private def symm {R : Type*} (z : T R) : Matrix (Fin 2) (Fin 2) R :=
  !![z.1, z.2.1; z.2.1, z.2.2]

private lemma symmIff {R : Type*} [CommRing R] (x y : T R) :
    IsUnit ((symm x - symm y).det) ↔ good x y := by rw [det_fin_two, good, pow_two]; rfl

private lemma graphs {R : Type*} [CommRing R] (x y : T R) :
    let X := symm x
    let Y := symm y
    (∀ u v : Fin 2 → R,
        ∃! t : (Fin 2 → R) × (Fin 2 → R), X *ᵥ t.1 + Y *ᵥ t.2 = u ∧ t.1 + t.2 = v) ↔
      good x y := by
  dsimp only
  rw [← symmIff, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  let X := symm x; let Y := symm y; change _ ↔ Function.Surjective (X - Y).mulVec
  constructor
  · intro h u; obtain ⟨⟨a, b⟩, ⟨v, z⟩, _⟩ := h u 0; refine ⟨a, ?_⟩
    have e : b = -a := eq_neg_of_add_eq_zero_right z; rw [e, Matrix.mulVec_neg] at v
    rw [Matrix.sub_mulVec, sub_eq_add_neg]; exact v
  · intro h u v; have hu := Matrix.mulVec_surjective_iff_isUnit.mp h
    have inj := Matrix.mulVec_injective_of_isUnit hu; obtain ⟨a, ha⟩ := h (u - Y *ᵥ v)
    rw [Matrix.sub_mulVec] at ha
    refine ⟨(a, v - a), ⟨?_, by change a + (v - a) = v; abel⟩, ?_⟩
    · change X *ᵥ a + Y *ᵥ (v - a) = u; rw [Matrix.mulVec_sub]
      calc
        _ = (X *ᵥ a - Y *ᵥ a) + Y *ᵥ v := by abel
        _ = u := by rw [ha]; abel
    · rintro ⟨a', b'⟩ ⟨eq, ev⟩; change X *ᵥ a' + Y *ᵥ b' = u at eq
      change a' + b' = v at ev; have eb : b' = v - a' := by rw [← ev]; abel
      rw [eb, Matrix.mulVec_sub] at eq
      have aa : a' = a := by
        apply inj
        rw [Matrix.sub_mulVec, Matrix.sub_mulVec, ha, ← eq]; abel
      exact Prod.ext aa (eb.trans (congrArg (v - ·) aa))

/-- **Maximal transverse families in a genus-two anticanonical chart.**
In $R^2\oplus R^2$ use the split symplectic form
$\langle(x,y),(x',y')\rangle=x^t y'-y^t x'$. A graph transverse to the first
summand is $\{(My,y):y\in R^2\}$ with $M=\begin{pmatrix}a&b\\b&c\end{pmatrix}$
when it is isotropic. Two such graphs are complementary precisely when
$(a-a')(c-c')-(b-b')^2$ is a unit. A maximal family cannot be enlarged
inside this chart while retaining pairwise complementarity.

Over $\mathbf F_3$ there are 54 maximal families of size four, 27 of size seven
and nine of size nine; no other size occurs. The size-nine families are affine
planes. No affine plane contains any of the smaller maximal families. Over
$\mathbf Z/9$ every maximal family reduces bijectively onto a maximal family
over $\mathbf F_3$. A base family of size $k$ has exactly $27^k$ lifts.

Source: Ana Caraiani,
[*Lecture notes on perfectoid Shimura varieties*](https://swc-math.github.io/aws/2017/2017CaraianiNotes.pdf#page=34),
expanded lecture notes for the Arizona Winter School 2017 (undated copy), §4.2, description of the
anticanonical part and Lemma 4.2.2, p. 34. The transverse isotropic level structure is the input.
The finite families and their lifts are derived here.
-/
public theorem
  maximal_families_of_pairwise_transverse_anticanonical_graphs_at_three_and_nine :
    let V (R : Type) := R × R × R
    let M (R : Type) (x : V R) : Matrix (Fin 2) (Fin 2) R := !![x.1, x.2.1; x.2.1, x.2.2]
    let linked (R : Type) [CommRing R] (x y : V R) : Prop := IsUnit ((M R x - M R y).det)
    let clique (R : Type) [CommRing R] (S : Finset (V R)) : Prop :=
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → linked R a b
    let Max (R : Type) [CommRing R] (S : Finset (V R)) : Prop :=
      clique R S ∧ ∀ W : Finset (V R), clique R W → S ⊆ W → W = S
    let red : V (ZMod 9) → V (ZMod 3) := fun x => (x.1.val, x.2.1.val, x.2.2.val)
    (∀ (R : Type) [CommRing R] (x y : V R),
        linked R x y ↔
          ∀ u v : Fin 2 → R,
            ∃! t : (Fin 2 → R) × (Fin 2 → R),
              M R x *ᵥ t.1 + M R y *ᵥ t.2 = u ∧ t.1 + t.2 = v) ∧
      ∃ H : Finset (Finset (V (ZMod 3))),
        (∀ S, S ∈ H ↔ Max (ZMod 3) S) ∧
          (∀ k : ℕ,
              (H.filter (fun S => S.card = k)).card =
                (if k = 4 then 54 else if k = 7 then 27 else if k = 9 then 9 else 0)) ∧
            (∀ S ∈ H,
                (S.card = 9 ↔
                    ∃ a : V (ZMod 3),
                      a ≠ 0 ∧
                        ∃ d : ZMod 3,
                          S =
                            univ.filter
                              (fun z : V (ZMod 3) =>
                                a.1 * z.1 + a.2.1 * z.2.1 + a.2.2 * z.2.2 = d)) ∧
                  (S.card = 9 ↔
                    ∃ a : V (ZMod 3),
                      a ≠ 0 ∧
                        ∃ d : ZMod 3,
                          ∀ z ∈ S, a.1 * z.1 + a.2.1 * z.2.1 + a.2.2 * z.2.2 = d)) ∧
              (∀ Q : Finset (V (ZMod 9)),
                  Max (ZMod 9) Q ↔ clique (ZMod 9) Q ∧ Q.image red ∈ H) ∧
                (∀ Q : Finset (V (ZMod 9)),
                    Max (ZMod 9) Q → Q.card = (Q.image red).card) ∧
                  ∀ S ∈ H,
                    Nat.card
                        { Q : Finset (V (ZMod 9)) // Max (ZMod 9) Q ∧ Q.image red = S } =
                      27 ^ S.card := by
  intro V M linked clique Max red
  have bx (x y : T K) : linked K x y ↔ rel x y := (symmIff x y).trans isUnit_iff_ne_zero
  have base (S : Finset (T K)) : clique K S ↔ TransverseGraphFamilies.clique rel S := by
    change (∀ a ∈ S, ∀ b ∈ S, a ≠ b → linked K a b) ↔ _; simp only [bx]; rfl
  have mx (S : Finset (T K)) : Max K S ↔ maximal rel S := by
    change (clique K S ∧ ∀ W, clique K W → S ⊆ W → W = S) ↔ _; simp only [base, maximal]
    rfl
  have up (S : Finset (T K₉)) : clique K₉ S ↔ TransverseGraphFamilies.clique good S := by
    have bu (x y : T K₉) : linked K₉ x y ↔ good x y := symmIff x y
    change (∀ a ∈ S, ∀ b ∈ S, a ≠ b → linked K₉ a b) ↔ _; simp only [bu]; rfl
  have ux (S : Finset (T K₉)) : Max K₉ S ↔ maximal good S := by
    change (clique K₉ S ∧ ∀ W, clique K₉ W → S ⊆ W → W = S) ↔ _; simp only [up, maximal]
    rfl
  refine
    ⟨fun R _ x y => (symmIff x y).trans (graphs x y).symm, H, fun S =>
      (maxBase S).trans (mx S).symm, counts, fun S h => ⟨fullPlane S h, planeEq S h⟩, ?_,
      ?_, ?_⟩
  · intro Q; rw [ux, maximalIff, up, maxBase]; rfl
  · intro Q h; exact (card_image_of_injOn (subHilift Q ((ux Q).mp h).1)).symm
  · intro S hs
    have eq :
      (fun Q : Finset (T K₉) => Max K₉ Q ∧ Q.image red = S) =
        (fun Q => maximal good Q ∧ Q.image red = S) :=
      by funext Q; rw [ux]
    rw [eq]; exact liftCount S ((maxBase _).mp hs)


end TransverseGraphFamilies
