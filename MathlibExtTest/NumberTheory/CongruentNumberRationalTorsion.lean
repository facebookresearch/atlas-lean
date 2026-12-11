/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CongruentNumberRationalTorsion
import Mathlib.Tactic.NormNum

open WeierstrassCurve WeierstrassCurve.Affine

-- The affine criterion also applies to a nonintegral parameter.
example : ¬ IsOfFinAddOrder (Point.some (-1) (3 / 4)
    (W' := (⟨0, 0, 0, -(5 / 4) ^ 2, 0⟩ : WeierstrassCurve ℚ))
    (by norm_num [nonsingular_iff, equation_iff])) := by
  rw [isOfFinAddOrder_some_congruentNumberCurve_iff (n := 5 / 4) (by norm_num)]
  norm_num
