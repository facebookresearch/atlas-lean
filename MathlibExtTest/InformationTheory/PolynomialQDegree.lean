/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PolynomialQDegree
import Mathlib.Algebra.Field.ZMod

/-! # Tests for digit-sum degree: cancellation, carries and modular reduction -/

namespace Polynomial

private abbrev P := (ZMod 2)[X]

-- Cancellation removes the whole support, even when both summands have positive degree.
example : qDegree 2 ((1 : ZMod 2) • (X ^ 7 : P) + (-1 : ZMod 2) • X ^ 7) = 0 := by
  rw [one_smul, neg_smul, one_smul, add_neg_cancel]
  simp [qDegree]

-- 3 + 1 = 4 changes 11₂ + 1₂ to 100₂: the product bound need not be an equality.
example : qDegree 2 ((X ^ 3 : P) * X) = 1 ∧ qDegree 2 (X ^ 3 : P) + qDegree 2 (X : P) = 3 := by
  rw [← pow_succ]
  simp only [qDegree, support_X_pow, support_X, Finset.sup_singleton]
  decide

-- Reduction folds the binary exponent 111₂ to 1, and its reduced monomial can cancel another.
example : let M : P := X ^ 4 - X
    qDegree 2 (X ^ 7 : P) = 3 ∧ X ^ 7 %ₘ M = X ∧ qDegree 2 (X ^ 7 %ₘ M) = 1 ∧
      qDegree 2 ((X ^ 7 - X) %ₘ M) = 0 := by
  intro M
  have hM : M.Monic := monic_X_pow_sub (by rw [degree_X]; decide)
  have hd : M ∣ X ^ 7 - X := ⟨X ^ 3 + 1, by dsimp [M]; ring⟩
  have hx : X %ₘ M = X := (modByMonic_eq_self_iff hM).2 (by
    rw [degree_X_pow_sub_X (by decide : 1 < 4), degree_X]; decide)
  have hr := (modByMonic_eq_of_dvd_sub hM hd).trans hx
  rw [hr, (modByMonic_eq_zero_iff_dvd hM).2 hd]
  simp only [qDegree, support_X_pow, support_X, support_zero, Finset.sup_empty, Finset.sup_singleton]
  decide

end Polynomial
