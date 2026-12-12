/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.HalfIntegralNormDivision

example (x y : QuadraticAlgebra ℤ (-3) 1) (hy : y ≠ 0) :
    ∃ q, 16 * (x - y*q).norm ≤ 15 * y.norm := by
  obtain ⟨q,h,-⟩ :=
    QuadraticAlgebra.halfIntegral_norm_division (k := 3) (by decide) (by decide) x y hy
  exact ⟨q,h⟩
