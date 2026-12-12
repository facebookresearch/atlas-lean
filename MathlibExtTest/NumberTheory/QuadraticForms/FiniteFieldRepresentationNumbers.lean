/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.FiniteFieldRepresentationNumbers


example {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) :
    (Nat.card {z : F × F // z.1 ^ 2 + z.2 ^ 2 = 1} : ℤ) =
      (Fintype.card F : ℤ) - quadraticChar F (-1) := by
  simpa [sub_eq_add_neg] using FiniteField.card_binary_norm_fiber hF (neg_ne_zero.mpr one_ne_zero) 1
