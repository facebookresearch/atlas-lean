/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AlgebraicArgumentTrig
import Mathlib.RingTheory.Algebraic.Integral

-- In particular the tangent of one radian cannot be any rational number.
example (r : ℚ) : Complex.tan 1 ≠ (r : ℂ) := by
  intro h
  exact (Complex.transcendental_sin_cos_tan_of_algebraic isAlgebraic_one one_ne_zero).2.2
    (h ▸ isAlgebraic_algebraMap r)
