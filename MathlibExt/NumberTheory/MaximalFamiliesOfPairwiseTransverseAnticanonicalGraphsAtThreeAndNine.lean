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

/- Table `family`: the 90 maximal sets of pairwise related points of `T K = (ZMod 3)^3`, where
`rel a b` says that `(a.1-b.1)*(a.2.2-b.2.2) - (a.2.1-b.2.1)^2` is nonzero. A point is stored
as its index `j` in `0..26`, with `pt j = (j/9, j/3 % 3, j % 3)` (inverse `loc`); each entry
is the increasing list of the indices of one maximal set, and the entries are listed in
lexicographic order. There are 54 sets of size 4, 27 of size 7 and 9 of size 9. Nothing is
trusted: `check i` below is proved by `decide +kernel` for every `i`, and it re-checks that
entry `i` is a clique, that no point can be added to it, and the size facts. The tables are
produced by the generator in the comment after `extension`. -/
private def family (i : I) : Finset (T K) :=
  ((#[[0, 3, 6, 11, 14, 17, 19, 22, 25], [0, 3, 7, 15], [0, 3, 7, 17, 19, 22, 24],
              [0, 3, 8, 11, 14, 15, 25], [0, 3, 8, 24], [0, 4, 6, 12], [0, 4, 6, 14, 19, 21, 25],
              [0, 4, 7, 10, 12, 15, 20], [0, 4, 7, 19], [0, 4, 8, 10, 14, 15, 20, 21, 25],
              [0, 5, 6, 11, 12, 17, 22], [0, 5, 6, 21], [0, 5, 7, 10, 12, 17, 20, 22, 24],
              [0, 5, 8, 10, 20, 21, 24], [0, 5, 8, 11], [0, 10, 14, 17, 20, 22, 25],
              [0, 11, 12, 15], [0, 19, 21, 24], [1, 3, 6, 9], [1, 3, 6, 11, 18, 22, 25],
              [1, 3, 7, 9, 13, 15, 23], [1, 3, 7, 22], [1, 3, 8, 11, 13, 15, 18, 23, 25],
              [1, 4, 6, 9, 12, 16, 26], [1, 4, 6, 25], [1, 4, 7, 9, 12, 15, 20, 23, 26],
              [1, 4, 8, 15, 20, 23, 25], [1, 4, 8, 16], [1, 5, 6, 11, 12, 16, 18, 22, 26],
              [1, 5, 7, 12, 20, 22, 26], [1, 5, 7, 13], [1, 5, 8, 11, 13, 16, 18], [1, 5, 8, 20],
              [1, 9, 13, 16], [1, 11, 12, 15, 18, 23, 26], [1, 20, 22, 25],
              [2, 3, 6, 9, 14, 17, 19], [2, 3, 6, 18], [2, 3, 7, 9, 13, 17, 19, 23, 24],
              [2, 3, 8, 13, 18, 23, 24], [2, 3, 8, 14], [2, 4, 6, 9, 14, 16, 19, 21, 26],
              [2, 4, 7, 9, 19, 23, 26], [2, 4, 7, 10], [2, 4, 8, 10, 14, 16, 21], [2, 4, 8, 23],
              [2, 5, 6, 16, 18, 21, 26], [2, 5, 6, 17], [2, 5, 7, 10, 13, 17, 24], [2, 5, 7, 26],
              [2, 5, 8, 10, 13, 16, 18, 21, 24], [2, 9, 13, 16, 19, 21, 24], [2, 10, 14, 17],
              [2, 18, 23, 26], [3, 9, 14, 15], [3, 11, 13, 17, 19, 23, 25], [3, 18, 22, 24],
              [4, 9, 14, 15, 20, 21, 26], [4, 10, 12, 16], [4, 19, 23, 25],
              [5, 10, 12, 16, 18, 22, 24], [5, 11, 13, 17], [5, 20, 21, 26], [6, 9, 12, 17],
              [6, 11, 14, 16, 19, 22, 26], [6, 18, 21, 25], [7, 9, 12, 17, 20, 23, 24],
              [7, 10, 13, 15], [7, 19, 22, 26], [8, 10, 13, 15, 18, 21, 25], [8, 11, 14, 16],
              [8, 20, 23, 24], [9, 12, 16, 24], [9, 13, 15, 21], [9, 14, 17, 20], [9, 20, 21, 24],
              [10, 12, 15, 18], [10, 13, 17, 25], [10, 14, 16, 22], [10, 18, 22, 25],
              [11, 12, 17, 23], [11, 13, 16, 19], [11, 14, 15, 26], [11, 19, 23, 26],
              [12, 18, 23, 24], [13, 19, 21, 25], [14, 20, 22, 26], [15, 18, 21, 26],
              [16, 19, 22, 24], [17, 20, 23, 25]].getD
          i.val []).map
      pt).toFinset

private def H : Finset (Finset (T K)) :=
  univ.image family

/- Table `extension`: row `i`, column `loc a` holds the index of the first entry of `family`
that contains the point `a` together with every point of `family i` related to `a`. It is the
witness used by `extend` to grow any clique into a maximal one; `check i` re-checks every row
with `decide +kernel`. Row `i` is the `i`-th inner array, and the outer `getD` defaults are
never reached for `i < 90` and `loc a < 27`. -/
private def extension (i : I) (a : T K) : I :=
  Fin.ofNat 90
    ((((#[#[0, 19, 36, 0, 6, 10, 0, 2, 3, 36, 15, 0, 10, 55, 0, 3, 64, 0, 19, 0, 15, 6, 0, 55, 2,
                0, 64],
              #[1, 20, 38, 1, 7, 12, 0, 1, 3, 20, 7, 3, 7, 20, 3, 1, 23, 2, 22, 2, 7, 9, 2, 20, 2,
                3, 25],
              #[2, 21, 38, 2, 8, 12, 0, 2, 4, 38, 12, 0, 12, 38, 0, 1, 88, 2, 56, 2, 12, 17, 2, 38,
                2, 0, 68],
              #[3, 22, 40, 3, 9, 14, 0, 1, 3, 54, 9, 3, 16, 22, 3, 3, 70, 0, 22, 0, 9, 9, 0, 22, 4,
                3, 82],
              #[4, 22, 39, 4, 9, 13, 0, 2, 4, 38, 13, 3, 12, 39, 3, 3, 50, 2, 39, 2, 13, 13, 2, 39,
                4, 3, 23],
              #[5, 23, 41, 0, 5, 10, 5, 7, 9, 23, 7, 10, 5, 20, 6, 7, 23, 10, 28, 6, 7, 6, 10, 25,
                12, 6, 23],
              #[6, 24, 41, 0, 6, 11, 6, 8, 9, 41, 9, 0, 5, 85, 6, 9, 41, 0, 65, 6, 9, 6, 0, 59, 17,
                6, 41],
              #[7, 25, 43, 1, 7, 12, 5, 7, 9, 25, 7, 16, 7, 67, 9, 7, 58, 12, 76, 8, 7, 9, 12, 25,
                12, 9, 25],
              #[8, 25, 42, 2, 8, 12, 6, 8, 9, 42, 7, 0, 7, 38, 6, 7, 41, 2, 19, 8, 7, 6, 2, 42, 2,
                6, 42],
              #[9, 26, 44, 3, 9, 13, 6, 7, 9, 57, 9, 3, 7, 69, 9, 9, 44, 15, 69, 6, 9, 9, 15, 26,
                13, 9, 57],
              #[10, 28, 47, 0, 5, 10, 10, 12, 14, 63, 12, 10, 10, 61, 0, 16, 28, 10, 28, 0, 12, 11,
                10, 80, 12, 0, 28],
              #[11, 28, 46, 0, 6, 11, 11, 12, 13, 41, 13, 10, 10, 50, 6, 9, 46, 10, 46, 6, 13, 11,
                10, 20, 13, 6, 46],
              #[12, 29, 48, 2, 7, 12, 10, 12, 13, 66, 12, 10, 12, 48, 15, 7, 60, 12, 60, 2, 12, 13,
                12, 66, 12, 15, 29],
              #[13, 32, 50, 4, 9, 13, 11, 12, 13, 75, 13, 14, 12, 50, 9, 9, 50, 12, 50, 17, 13, 13,
                12, 71, 13, 9, 62],
              #[14, 31, 50, 3, 9, 14, 10, 12, 14, 18, 13, 14, 10, 31, 3, 3, 31, 10, 31, 0, 13, 13,
                10, 22, 13, 3, 28],
              #[15, 35, 52, 0, 9, 12, 0, 12, 9, 74, 15, 0, 12, 77, 15, 9, 78, 15, 79, 0, 15, 9, 15,
                89, 12, 15, 86],
              #[16, 34, 36, 3, 7, 10, 10, 7, 3, 25, 7, 16, 16, 22, 3, 16, 28, 10, 34, 0, 7, 9, 10,
                34, 12, 3, 34],
              #[17, 18, 51, 2, 6, 13, 6, 2, 13, 51, 13, 0, 12, 51, 6, 9, 51, 2, 50, 17, 13, 17, 2,
                38, 17, 6, 41],
              #[0, 18, 36, 18, 23, 28, 18, 20, 22, 18, 7, 19, 23, 20, 36, 20, 23, 36, 19, 36, 25,
                41, 19, 20, 38, 19, 23],
              #[0, 19, 37, 19, 24, 28, 19, 21, 22, 18, 79, 19, 28, 22, 0, 22, 28, 0, 19, 0, 35, 65,
                19, 22, 56, 19, 28],
              #[1, 20, 38, 20, 25, 30, 18, 20, 22, 20, 67, 22, 25, 20, 54, 20, 33, 38, 22, 38, 25,
                73, 21, 20, 38, 22, 25],
              #[2, 21, 38, 21, 25, 29, 19, 21, 22, 20, 12, 19, 29, 20, 0, 20, 28, 2, 19, 2, 29, 6,
                21, 20, 2, 19, 29],
              #[3, 22, 39, 22, 26, 31, 19, 20, 22, 20, 69, 22, 34, 22, 3, 22, 31, 55, 22, 55, 26,
                69, 19, 22, 39, 22, 34],
              #[5, 23, 41, 18, 23, 28, 23, 25, 27, 23, 58, 28, 23, 33, 41, 25, 23, 63, 28, 41, 25,
                41, 28, 25, 72, 24, 23],
              #[6, 24, 41, 19, 24, 28, 24, 25, 26, 23, 9, 19, 23, 22, 6, 26, 23, 0, 19, 6, 26, 6,
                19, 26, 2, 24, 23],
              #[7, 25, 42, 20, 25, 29, 23, 25, 26, 25, 7, 34, 25, 20, 57, 25, 23, 66, 34, 42, 25,
                57, 29, 25, 66, 26, 25],
              #[9, 26, 45, 22, 26, 32, 24, 25, 26, 25, 9, 22, 25, 22, 9, 26, 27, 89, 22, 59, 26, 9,
                35, 26, 71, 26, 25],
              #[9, 27, 44, 22, 27, 31, 23, 25, 27, 23, 44, 31, 23, 31, 44, 26, 27, 0, 31, 41, 26,
                44, 28, 26, 50, 26, 23],
              #[10, 28, 46, 19, 23, 28, 28, 29, 31, 23, 60, 28, 28, 31, 64, 34, 28, 10, 28, 64, 29,
                46, 28, 34, 60, 19, 28],
              #[12, 29, 49, 21, 25, 29, 28, 29, 32, 25, 12, 28, 29, 30, 86, 25, 28, 12, 28, 68, 29,
                62, 29, 25, 12, 35, 29],
              #[12, 30, 48, 20, 25, 30, 28, 30, 31, 20, 48, 31, 29, 30, 0, 20, 31, 48, 31, 38, 29,
                50, 29, 20, 48, 22, 29],
              #[14, 31, 50, 22, 27, 31, 28, 30, 31, 33, 50, 31, 28, 31, 70, 22, 31, 61, 31, 81, 32,
                50, 28, 22, 50, 22, 28],
              #[13, 32, 50, 22, 26, 32, 28, 29, 32, 25, 13, 31, 29, 31, 9, 26, 31, 12, 31, 0, 32,
                13, 29, 26, 13, 26, 29],
              #[0, 33, 51, 20, 23, 31, 23, 20, 31, 33, 50, 31, 23, 33, 41, 20, 33, 38, 31, 51, 25,
                51, 28, 20, 51, 22, 23],
              #[16, 34, 53, 22, 25, 28, 28, 25, 22, 25, 76, 34, 34, 22, 82, 34, 28, 80, 34, 83, 25,
                87, 28, 34, 84, 22, 34],
              #[15, 35, 36, 19, 26, 29, 19, 29, 26, 25, 15, 19, 29, 22, 15, 26, 28, 15, 19, 0, 35,
                9, 35, 26, 12, 35, 29],
              #[0, 18, 36, 36, 41, 47, 36, 38, 40, 36, 52, 0, 63, 38, 36, 54, 41, 36, 37, 36, 74,
                41, 0, 38, 38, 0, 41],
              #[0, 19, 37, 37, 41, 46, 37, 38, 39, 36, 50, 19, 28, 39, 36, 22, 46, 36, 37, 36, 7,
                46, 19, 39, 39, 19, 46],
              #[2, 20, 38, 38, 42, 48, 36, 38, 39, 38, 48, 55, 66, 38, 36, 20, 51, 38, 39, 38, 66,
                51, 2, 38, 38, 55, 42],
              #[4, 22, 39, 39, 45, 50, 37, 38, 39, 38, 50, 22, 84, 39, 40, 22, 50, 38, 39, 38, 71,
                50, 56, 39, 39, 22, 53],
              #[3, 22, 40, 40, 44, 50, 36, 38, 40, 36, 44, 3, 5, 39, 40, 3, 44, 36, 39, 36, 9, 44,
                0, 39, 39, 3, 41],
              #[6, 23, 41, 36, 41, 46, 41, 42, 44, 41, 44, 64, 23, 51, 41, 57, 41, 36, 46, 41, 57,
                41, 64, 42, 51, 6, 41],
              #[8, 25, 42, 38, 42, 49, 41, 42, 45, 42, 43, 83, 25, 38, 41, 25, 41, 38, 53, 42, 25,
                41, 68, 42, 38, 59, 42],
              #[7, 25, 43, 38, 43, 48, 41, 43, 44, 42, 43, 0, 7, 48, 44, 7, 44, 48, 50, 42, 7, 44,
                12, 42, 48, 9, 42],
              #[9, 27, 44, 40, 44, 50, 41, 43, 44, 41, 44, 70, 58, 50, 44, 9, 44, 52, 50, 41, 9,
                44, 78, 45, 50, 9, 41],
              #[9, 26, 45, 39, 45, 50, 41, 42, 45, 42, 44, 22, 25, 39, 44, 26, 44, 38, 39, 42, 26,
                44, 0, 45, 39, 26, 42],
              #[11, 28, 46, 37, 41, 46, 46, 49, 50, 41, 50, 28, 28, 50, 41, 87, 46, 47, 46, 41, 62,
                46, 28, 53, 50, 65, 46],
              #[10, 28, 47, 36, 41, 47, 47, 48, 50, 36, 48, 10, 10, 48, 36, 1, 46, 47, 46, 36, 12,
                46, 10, 38, 48, 0, 46],
              #[12, 30, 48, 38, 43, 48, 47, 48, 50, 38, 48, 61, 12, 48, 52, 67, 50, 48, 50, 38, 12,
                50, 12, 38, 48, 77, 49],
              #[12, 29, 49, 38, 42, 49, 46, 49, 50, 42, 48, 28, 29, 48, 41, 25, 46, 48, 46, 42, 29,
                46, 29, 42, 48, 0, 49],
              #[13, 31, 50, 39, 44, 50, 46, 48, 50, 51, 50, 31, 60, 50, 44, 69, 50, 48, 50, 51, 13,
                50, 60, 39, 50, 69, 46],
              #[17, 33, 51, 38, 41, 50, 41, 38, 50, 51, 50, 81, 72, 51, 41, 73, 51, 38, 50, 51, 75,
                51, 88, 38, 51, 85, 41],
              #[15, 18, 52, 36, 44, 48, 36, 48, 44, 36, 52, 0, 12, 48, 52, 9, 44, 52, 50, 36, 15,
                44, 15, 38, 48, 15, 41],
              #[0, 34, 53, 39, 42, 46, 46, 42, 39, 42, 50, 34, 34, 39, 41, 34, 46, 38, 53, 42, 25,
                46, 28, 53, 39, 22, 53],
              #[3, 20, 36, 54, 57, 10, 36, 20, 3, 54, 9, 3, 25, 20, 54, 54, 41, 36, 22, 36, 57, 57,
                0, 20, 38, 3, 57],
              #[0, 22, 38, 55, 59, 61, 0, 38, 22, 38, 77, 55, 80, 55, 0, 22, 81, 55, 22, 55, 89,
                85, 0, 55, 38, 55, 83],
              #[2, 19, 39, 56, 5, 60, 19, 2, 39, 38, 60, 19, 60, 39, 0, 22, 60, 2, 56, 2, 12, 50,
                56, 39, 56, 19, 28],
              #[9, 25, 41, 54, 57, 62, 41, 25, 9, 57, 9, 82, 25, 73, 57, 57, 41, 74, 87, 41, 57,
                57, 86, 25, 75, 9, 57],
              #[7, 23, 44, 0, 58, 60, 23, 7, 44, 23, 58, 28, 58, 50, 44, 7, 58, 12, 60, 41, 7, 44,
                60, 25, 60, 9, 23],
              #[6, 26, 42, 55, 59, 10, 6, 42, 26, 42, 9, 55, 25, 55, 6, 26, 41, 55, 22, 59, 26, 6,
                0, 59, 38, 59, 42],
              #[12, 28, 50, 56, 58, 60, 28, 12, 50, 72, 60, 28, 60, 50, 78, 76, 60, 12, 60, 88, 12,
                50, 60, 84, 60, 79, 28],
              #[10, 31, 48, 55, 5, 61, 10, 48, 31, 38, 48, 61, 10, 61, 0, 22, 31, 61, 31, 55, 12,
                50, 10, 55, 48, 55, 28],
              #[13, 29, 46, 0, 57, 62, 46, 29, 13, 57, 13, 28, 29, 50, 57, 57, 46, 12, 46, 41, 62,
                62, 29, 25, 13, 9, 62],
              #[10, 23, 36, 36, 23, 10, 63, 66, 3, 63, 12, 10, 63, 38, 36, 25, 23, 63, 28, 36, 66,
                41, 10, 66, 66, 0, 23],
              #[0, 28, 41, 0, 41, 28, 64, 68, 70, 41, 78, 64, 28, 81, 64, 82, 64, 0, 28, 64, 86,
                41, 64, 83, 88, 0, 64],
              #[6, 19, 46, 19, 6, 46, 65, 1, 69, 41, 69, 19, 28, 69, 6, 69, 46, 0, 65, 6, 9, 65,
                19, 22, 50, 65, 46],
              #[12, 25, 38, 38, 25, 12, 63, 66, 71, 66, 12, 80, 66, 38, 74, 25, 72, 66, 84, 38, 66,
                75, 12, 66, 66, 89, 25],
              #[7, 20, 48, 20, 7, 48, 0, 67, 69, 20, 67, 22, 7, 67, 9, 67, 50, 48, 69, 38, 7, 69,
                12, 20, 48, 69, 25],
              #[2, 29, 42, 2, 42, 29, 64, 68, 3, 42, 12, 64, 29, 38, 64, 25, 64, 2, 28, 68, 29, 41,
                68, 42, 2, 0, 68],
              #[9, 22, 50, 22, 9, 50, 65, 67, 69, 73, 69, 22, 76, 69, 9, 69, 50, 77, 69, 85, 9, 69,
                79, 22, 50, 69, 87],
              #[3, 31, 44, 3, 44, 31, 64, 1, 70, 41, 44, 70, 28, 31, 70, 3, 70, 0, 31, 64, 9, 44,
                64, 22, 50, 3, 64],
              #[13, 26, 39, 39, 26, 13, 0, 66, 71, 66, 13, 22, 66, 39, 9, 26, 50, 66, 39, 38, 71,
                13, 12, 71, 71, 26, 25],
              #[12, 23, 51, 38, 23, 60, 23, 66, 50, 72, 60, 28, 72, 51, 41, 25, 72, 66, 60, 51, 66,
                51, 60, 66, 72, 0, 23],
              #[9, 20, 51, 20, 57, 50, 41, 20, 69, 73, 69, 22, 25, 73, 57, 73, 51, 38, 69, 51, 57,
                73, 0, 20, 51, 69, 57],
              #[15, 25, 36, 36, 57, 12, 36, 66, 9, 74, 15, 0, 66, 38, 74, 57, 41, 74, 19, 36, 74,
                57, 15, 66, 66, 15, 57],
              #[13, 25, 51, 38, 57, 13, 41, 66, 13, 75, 13, 0, 66, 51, 57, 57, 51, 66, 50, 51, 75,
                75, 12, 66, 75, 9, 57],
              #[7, 34, 50, 22, 7, 60, 28, 7, 69, 25, 76, 34, 76, 69, 9, 76, 60, 12, 76, 0, 7, 69,
                60, 34, 60, 69, 34],
              #[15, 22, 48, 55, 9, 48, 0, 48, 69, 38, 77, 55, 12, 77, 15, 69, 50, 77, 69, 55, 15,
                69, 15, 55, 48, 77, 23],
              #[15, 28, 44, 0, 44, 60, 64, 12, 44, 41, 78, 64, 60, 50, 78, 9, 78, 15, 60, 64, 15,
                44, 78, 20, 60, 15, 64],
              #[15, 19, 50, 19, 9, 60, 19, 12, 69, 18, 79, 19, 60, 69, 15, 69, 60, 15, 79, 0, 15,
                69, 79, 22, 60, 79, 28],
              #[10, 34, 38, 55, 25, 10, 10, 66, 22, 66, 12, 80, 80, 55, 0, 34, 28, 80, 34, 55, 66,
                6, 10, 80, 66, 55, 34],
              #[0, 31, 51, 55, 41, 31, 64, 38, 31, 51, 50, 81, 28, 81, 64, 22, 81, 55, 31, 81, 7,
                51, 64, 55, 51, 55, 64],
              #[3, 34, 41, 3, 57, 28, 64, 25, 3, 57, 9, 82, 34, 22, 82, 82, 64, 0, 34, 64, 57, 57,
                64, 34, 2, 3, 82],
              #[0, 34, 42, 55, 42, 28, 64, 42, 22, 42, 7, 83, 34, 55, 64, 34, 64, 55, 34, 83, 25,
                41, 64, 83, 38, 55, 83],
              #[12, 34, 39, 39, 25, 60, 28, 66, 39, 66, 60, 34, 84, 39, 0, 34, 60, 66, 84, 38, 66,
                50, 60, 84, 84, 22, 34],
              #[6, 22, 51, 55, 6, 50, 6, 38, 69, 51, 69, 55, 5, 85, 6, 69, 51, 55, 69, 85, 9, 85,
                0, 55, 51, 85, 41],
              #[15, 29, 41, 0, 57, 29, 64, 29, 9, 57, 15, 64, 29, 20, 86, 57, 64, 15, 28, 64, 86,
                57, 86, 25, 12, 15, 86],
              #[9, 34, 46, 22, 57, 46, 46, 25, 69, 57, 69, 34, 34, 69, 57, 87, 46, 0, 87, 41, 57,
                87, 28, 34, 50, 69, 87],
              #[2, 28, 51, 2, 41, 60, 64, 2, 50, 51, 60, 64, 60, 51, 64, 1, 88, 2, 60, 88, 12, 51,
                88, 38, 88, 0, 64],
              #[15, 26, 38, 55, 26, 12, 0, 66, 26, 66, 15, 55, 66, 55, 15, 26, 23, 89, 22, 55, 89,
                9, 15, 89, 66, 89, 25]]).getD
          i.val #[]).getD
      (loc a) 0))

/- Generator for `family` and `extension` (Python 3, standard library only). Running it prints
the two table literals exactly as they appear above, including the line breaks: the first
block replaces the literal in `family`, the second the literal in `extension`.

# Generator for the `family` and `extension` tables (Python 3, standard library only).
from itertools import combinations

def pt(j):  # the module's `pt`: index j in 0..26 <-> (j/9, j/3 % 3, j % 3) in (Z/3)^3
    return (j // 9, j // 3 % 3, j % 3)

def rel(i, j):  # the module's `rel`: (a1-b1)(a3-b3) - (a2-b2)^2 is nonzero mod 3
    a, b = pt(i), pt(j)
    return ((a[0] - b[0]) * (a[2] - b[2]) - (a[1] - b[1]) ** 2) % 3 != 0

def clique(S):
    return all(rel(a, b) for a, b in combinations(S, 2))

def maximal(S):
    return clique(S) and not any(all(rel(v, s) for s in S) for v in range(27) if v not in S)

# All maximal cliques (no clique has more than 9 points), each as an increasing index list,
# listed in lexicographic order.
family = sorted(list(S) for r in range(1, 10) for S in combinations(range(27), r) if maximal(S))

# extension[i][a]: the first family containing the point a together with every point of
# family i that is related to a.
def ext(i, a):
    need = {a} | {b for b in family[i] if rel(a, b)}
    return next(k for k, F in enumerate(family) if need <= set(F))

extension = [[ext(i, a) for a in range(27)] for i in range(len(family))]

def wrap(items, first, indent, last, width=100):
    lines, cur = [], first
    for k, it in enumerate(items):
        piece = it + ("," if k < len(items) - 1 else last)
        if len(cur) + len(piece) + 1 > width and cur.strip():
            lines.append(cur.rstrip())
            cur = indent
        cur += piece + " "
    lines.append(cur.rstrip())
    return lines

if __name__ == "__main__":
    fam = ["[" + ", ".join(map(str, F)) + "]" for F in family]
    print("\n".join(wrap(fam, "  ((#[", " " * 14, "].getD")))
    rows = []
    for k, R in enumerate(extension):
        rows += wrap([str(x) for x in R], ("    ((((#[#[" if k == 0 else " " * 14 + "#["),
                     " " * 16, "]" + ("," if k < len(extension) - 1 else "]).getD"))
    print("\n".join(rows))
-/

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
