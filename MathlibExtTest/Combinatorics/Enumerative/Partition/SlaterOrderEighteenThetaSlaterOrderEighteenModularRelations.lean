/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.SlaterOrderEighteenThetaSlaterOrderEighteenModularRelations
import Mathlib.Tactic.NormNum

/-!
# Tests for the order-eighteen modular relations

Each of the seven relations is specialized to the nonzero, nonreal point
`Complex.I / 2` in the open unit disk.

Source: A. Vanitha, M. P. Chaudhary, and Madiha Khanum, *Modular Relations for the
Rogers-Ramanujan-Slater Type Functions of Order Eighteen with Applications to Partitions*,
INTEGERS 24 (2024), Article A103, Theorem 1, Equations (12)-(18).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace SlaterOrderEighteenThetaSlaterOrderEighteenModularRelations

open MetaMathlibExt MetaMathlibExt.QPochhammer

local notation "q" => (Complex.I / 2)
local notation "f" => (fun k : ℕ => qPochhammerInfRaw (q ^ k) (q ^ k))
local notation "P" => (fun n : ℕ => ramanujanThetaRaw (-(q ^ n) ^ 7) (-(q ^ n) ^ 11) / f (6 * n))
local notation "Q" => (fun n : ℕ => ramanujanThetaRaw (-(q ^ n) ^ 5) (-(q ^ n) ^ 13) / f (6 * n))
local notation "R" => (fun n : ℕ => ramanujanThetaRaw (-(q ^ n)) (-(q ^ n) ^ 17) / f (6 * n))

private lemma norm_half_I : ‖q‖ < 1 := by
  norm_num [norm_div]

private lemma half_I_ne_zero : q ≠ 0 := by
  norm_num

example : P 1 * P 8 + q ^ 3 * Q 1 * Q 8 + q ^ 15 * R 1 * R 8 =
  1 / (2 * q * f 6 * f 48) *
      (f 2 ^ 5 * f 8 ^ 2 / (f 1 ^ 2 * f 4 ^ 2 * f 16) -
        f 9 ^ 2 * f 72 ^ 2 / (f 18 * f 144)) -
    q ^ 8 * (f 3 * f 18 ^ 2 * f 24 * f 144 ^ 2 / (f 6 ^ 2 * f 9 * f 48 ^ 2 * f 72)) :=
  (slaterOrderEighteen_modular_relations norm_half_I half_I_ne_zero).1

example : P 2 * P 7 + q ^ 3 * Q 2 * Q 7 + q ^ 15 * R 2 * R 7 =
  1 / (2 * q * f 12 * f 42) *
      (f 2 ^ 5 * f 14 ^ 2 / (f 1 ^ 2 * f 4 ^ 2 * f 28) -
        f 18 ^ 2 * f 63 ^ 2 / (f 36 * f 126)) -
    q ^ 8 * (f 6 * f 21 * f 36 ^ 2 * f 126 ^ 2 / (f 12 ^ 2 * f 18 * f 42 ^ 2 * f 63)) :=
  (slaterOrderEighteen_modular_relations norm_half_I half_I_ne_zero).2.1

example : P 3 * P 6 + q ^ 3 * Q 3 * Q 6 + q ^ 15 * R 3 * R 6 =
  1 / (2 * q) *
      (f 2 ^ 5 * f 18 / (f 1 ^ 2 * f 4 ^ 2 * f 36 ^ 2) -
        f 27 ^ 2 * f 54 ^ 2 / (f 18 * f 36 * f 54 * f 108)) -
    q ^ 8 * (f 9 * f 54 ^ 2 * f 108 ^ 2 / (f 18 * f 27 * f 36 ^ 2 * f 54)) :=
  (slaterOrderEighteen_modular_relations norm_half_I half_I_ne_zero).2.2.1

example : P 4 * P 5 + q ^ 3 * Q 4 * Q 5 + q ^ 15 * R 4 * R 5 =
  1 / (2 * q * f 24 * f 30) *
      (f 2 ^ 5 * f 20 ^ 2 / (f 1 ^ 2 * f 4 ^ 2 * f 40) -
        f 36 ^ 2 * f 45 ^ 2 / (f 72 * f 90)) -
    q ^ 8 * (f 12 * f 15 * f 72 ^ 2 * f 90 ^ 2 / (f 24 ^ 2 * f 30 ^ 2 * f 36 * f 45)) :=
  (slaterOrderEighteen_modular_relations norm_half_I half_I_ne_zero).2.2.2.1

example : P 1 * Q 2 - q ^ 3 * Q 1 * R 2 + q * R 1 * P 2 =
  1 / (2 * q * f 6 * f 12) * (f 9 ^ 2 * f 18 / f 36 - f 1 ^ 2 * f 2 / f 4) +
    q ^ 2 * (f 3 * f 18 * f 36 ^ 2 / (f 6 * f 9 * f 12 ^ 2)) :=
  (slaterOrderEighteen_modular_relations norm_half_I half_I_ne_zero).2.2.2.2.1

example : q ^ 5 * P 1 * Q 20 - q ^ 32 * Q 1 * R 20 + R 1 * P 20 =
  1 / (2 * q ^ 4 * f 6 * f 120) *
      (f 9 ^ 2 * f 180 ^ 2 / (f 18 * f 360) - f 4 ^ 2 * f 10 ^ 5 / (f 5 ^ 2 * f 8 * f 20 ^ 2)) +
    q ^ 17 * (f 3 * f 18 ^ 2 * f 60 * f 360 ^ 2 / (f 6 ^ 2 * f 9 * f 120 ^ 2 * f 180)) :=
  (slaterOrderEighteen_modular_relations norm_half_I half_I_ne_zero).2.2.2.2.2.1

example : q ^ 23 * P 1 * R 14 + Q 1 * P 14 - q ^ 6 * R 1 * Q 14 =
  1 / (2 * q ^ 2 * f 6 * f 84) *
      (f 9 ^ 2 * f 126 ^ 2 / (f 18 * f 252) - f 2 ^ 2 * f 14 ^ 5 / (f 4 * f 7 ^ 2 * f 28 ^ 2)) +
    q ^ 13 * (f 3 * f 18 ^ 2 * f 42 * f 252 ^ 2 / (f 6 ^ 2 * f 9 * f 84 ^ 2 * f 126)) :=
  (slaterOrderEighteen_modular_relations norm_half_I half_I_ne_zero).2.2.2.2.2.2

end SlaterOrderEighteenThetaSlaterOrderEighteenModularRelations
end MathlibExtTest.Combinatorics.Enumerative.Partition
