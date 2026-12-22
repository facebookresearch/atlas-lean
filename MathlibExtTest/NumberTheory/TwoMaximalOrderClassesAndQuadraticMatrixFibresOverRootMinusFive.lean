/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoMaximalOrderClassesAndQuadraticMatrixFibresOverRootMinusFive

import Mathlib

example (u v : ℤ) : ¬ ∀ a b : ℤ, 2 ∣ a - b ↔
    ∃ x y : ℤ, a = u * x - 5 * v * y ∧ b = u * y + v * x :=
  MetaMathlibExt.two_maximal_order_classes_and_quadratic_matrix_fibres_over_root_minus_five.2.1 u v
