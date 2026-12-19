/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SingularFibresOfTheMinusOneFiveTorsionModel

import Mathlib

example : ∀ x y : ℚ,
    ¬(y ^ 2 + (-7 * x ^ 2 + 6 * x - 1) * y + x ^ 5 = 0 ∧
      (-14 * x + 6) * y + 5 * x ^ 4 = 0 ∧ 2 * y - 7 * x ^ 2 + 6 * x - 1 = 0) := by
  intro x y h
  have e := ((MetaMathlibExt.singular_fibres_of_the_minus_one_five_torsion_model ℚ).1 x y).mp h
  norm_num at e
