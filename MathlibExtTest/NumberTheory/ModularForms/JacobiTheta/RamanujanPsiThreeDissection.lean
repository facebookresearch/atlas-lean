/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPsiFChi

/-! # Tests for the three-dissection of Ramanujan's psi function -/

open MetaMathlibExt QPochhammer

-- The singleton residue term has exponents 6 and 3; the other term is q ψ(q⁹).
example : ((3 - 1 : ℕ) / 2) = 1 ∧ (3 ^ 2 + 3 : ℕ) / 2 = 6 ∧
    (3 ^ 2 - 3 : ℕ) / 2 = 3 ∧ (3 ^ 2 - 1 : ℕ) / 8 = 1 := by decide

-- At q = 0, every factor is one; compute the left and right values separately.
example : qPochhammerInfRaw 0 0 ^ 2 / qPochhammerInfRaw 0 0 = 1 ∧
    qPochhammerInfRaw 0 0 * qPochhammerInfRaw 0 0 ^ 2 /
      (qPochhammerInfRaw 0 0 * qPochhammerInfRaw 0 0) +
        (0 : ℂ) * qPochhammerInfRaw 0 0 ^ 2 / qPochhammerInfRaw 0 0 = 1 := by
  have h : qPochhammerInfRaw 0 0 = 1 := by rw [qPochhammerInfRaw_eq_tprod]; simp
  simp only [h, one_pow, div_one, one_mul, zero_mul, add_zero, and_self]

-- Client: the center of the disk is allowed in the public identity.
example : qPochhammerInfRaw 0 0 ^ 2 / qPochhammerInfRaw 0 0 =
    qPochhammerInfRaw 0 0 * qPochhammerInfRaw 0 0 ^ 2 /
      (qPochhammerInfRaw 0 0 * qPochhammerInfRaw 0 0) := by
  simpa using ramanujanPsi_three_dissection 0 (by simp)
