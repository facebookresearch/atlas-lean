/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.SlaterOrderEighteenThetaSlaterOrderEighteenNonicRelations
import Mathlib.Tactic.NormNum

/-!
# Tests for the order-eighteen and nonic Rogers–Ramanujan relations

Each of the seven relations is specialized to the nonzero, nonreal point `Complex.I / 2`
in the open unit disk.

Source: A. Vanitha, M. P. Chaudhary, and Madiha Khanum, *Modular Relations for the
Rogers-Ramanujan-Slater Type Functions of Order Eighteen with Applications to Partitions*,
INTEGERS 24 (2024), Article A103, Theorem 2, Equations (21)-(27).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace SlaterOrderEighteenThetaSlaterOrderEighteenNonicRelations

open MetaMathlibExt MetaMathlibExt.QPochhammer

private noncomputable def q : ℂ := Complex.I / 2
private noncomputable def f (k : ℕ) : ℂ := qPochhammerInfRaw (q ^ k) (q ^ k)
private noncomputable def P (n : ℕ) : ℂ :=
  ramanujanThetaRaw (-(q ^ n) ^ 7) (-(q ^ n) ^ 11) / f (6 * n)
private noncomputable def Q (n : ℕ) : ℂ :=
  ramanujanThetaRaw (-(q ^ n) ^ 5) (-(q ^ n) ^ 13) / f (6 * n)
private noncomputable def R (n : ℕ) : ℂ :=
  ramanujanThetaRaw (-(q ^ n)) (-(q ^ n) ^ 17) / f (6 * n)
private noncomputable def A (n : ℕ) : ℂ :=
  ramanujanThetaRaw (-(q ^ n) ^ 4) (-(q ^ n) ^ 5) / f (3 * n)
private noncomputable def B (n : ℕ) : ℂ :=
  ramanujanThetaRaw (-(q ^ n) ^ 2) (-(q ^ n) ^ 7) / f (3 * n)
private noncomputable def C (n : ℕ) : ℂ :=
  ramanujanThetaRaw (-(q ^ n)) (-(q ^ n) ^ 8) / f (3 * n)

private lemma norm_q : ‖q‖ < 1 := by
  norm_num [q, norm_div]

example : P 1 * Q 1 * R 1 =
    qPochhammerInfRaw q (q ^ 2) * f 18 ^ 3 /
      (qPochhammerInfRaw (q ^ 3) (q ^ 6) * f 6 ^ 3) :=
  (slaterOrderEighteen_nonic_relations norm_q).1

example : (P 1 * A 2 + q ^ 3 * R 1 * C 2) / A 1 = f 9 ^ 2 / (f 6 * f 18) :=
  (slaterOrderEighteen_nonic_relations norm_q).2.1

example : (Q 1 * A 2 - q ^ 2 * R 1 * B 2) / B 1 = f 9 ^ 2 / (f 6 * f 18) :=
  (slaterOrderEighteen_nonic_relations norm_q).2.2.1

example : (P 1 * B 2 - q * Q 1 * C 2) / C 1 = f 9 ^ 2 / (f 6 * f 18) :=
  (slaterOrderEighteen_nonic_relations norm_q).2.2.2.1

example : (P 1 * A 2 + Q 1 * B 2 + q ^ 3 * R 1 * C 2) / A 1 =
    f 9 ^ 2 / (f 6 * f 18) + f 3 * f 18 ^ 2 / (f 6 ^ 2 * f 9) :=
  (slaterOrderEighteen_nonic_relations norm_q).2.2.2.2.1

example : (Q 1 * A 2 - q ^ 2 * R 1 * B 2 + P 1 * C 2) / B 1 =
    f 9 ^ 2 / (f 6 * f 18) + f 3 * f 18 ^ 2 / (f 6 ^ 2 * f 9) :=
  (slaterOrderEighteen_nonic_relations norm_q).2.2.2.2.2.1

example : (R 1 * A 2 + P 1 * B 2 - q * Q 1 * C 2) / C 1 =
    f 9 ^ 2 / (f 6 * f 18) + f 3 * f 18 ^ 2 / (f 6 ^ 2 * f 9) :=
  (slaterOrderEighteen_nonic_relations norm_q).2.2.2.2.2.2

end SlaterOrderEighteenThetaSlaterOrderEighteenNonicRelations
end MathlibExtTest.Combinatorics.Enumerative.Partition
