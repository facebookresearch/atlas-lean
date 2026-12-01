/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPsiFChi

/-! # Tests for the two-dissection of the square of Euler's product -/

open MetaMathlibExt QPochhammer

-- At q = 0, independently compute the values of the square and the two terms on the right.
example : qPochhammerInfRaw 0 0 ^ 2 = 1 ∧
    qPochhammerInfRaw 0 0 * qPochhammerInfRaw 0 0 ^ 5 /
      (qPochhammerInfRaw 0 0 ^ 2 * qPochhammerInfRaw 0 0 ^ 2) = 1 ∧
    (2 : ℂ) * 0 * qPochhammerInfRaw 0 0 * qPochhammerInfRaw 0 0 ^ 2 /
      qPochhammerInfRaw 0 0 = 0 := by
  have h : qPochhammerInfRaw 0 0 = 1 := by rw [qPochhammerInfRaw_eq_tprod]; simp
  simp [h]

-- For the first odd summand (index 1), negating both arguments negates the term.
example (q : ℂ) : ramanujanThetaTerm (-q) (-q) 1 = -q :=
  ramanujanThetaTerm_one (-q) (-q)

-- Client: the public dissection applies at the center of the disk.
example : qPochhammerInfRaw 0 0 ^ 2 =
    qPochhammerInfRaw 0 0 * qPochhammerInfRaw 0 0 ^ 5 /
      (qPochhammerInfRaw 0 0 ^ 2 * qPochhammerInfRaw 0 0 ^ 2) := by
  simpa using qPochhammer_two_dissection_square 0 (by simp)
