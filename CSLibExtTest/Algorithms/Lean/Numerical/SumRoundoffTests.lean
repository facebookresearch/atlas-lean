/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Numerical.SumRoundoff

/-!
# Tests for the roundoff of binary sums and differences

The rounding `fl` to nearest, ties to even, is a nearest float, so the errors of `fl (a + b)` and
`fl (a - b)` for floats `a` and `b` are floats bounded by `min |a| |b|`.
-/

open Cslib.Algorithms.Lean.FloatingPoint

namespace CSLibExtTest.Algorithms.Lean.Numerical.SumRoundoffTests

example (p : ℕ) (hp : 1 ≤ p) (a b : ℝ) (ha : IsFloat p a) (hb : IsFloat p b) :
    |fl p (a + b) - (a + b)| ≤ min |a| |b| ∧ IsFloat p (fl p (a + b) - (a + b)) :=
  (abs_nearest_roundoff_le_min_and_isFloat p hp a b ha hb).1 _ (isFloat_fl hp _)
    fun _ hf => abs_fl_sub_le_of_isFloat hp _ hf

example (p : ℕ) (hp : 1 ≤ p) (a b : ℝ) (ha : IsFloat p a) (hb : IsFloat p b) :
    IsFloat p (fl p (a - b) - (a - b)) :=
  ((abs_nearest_roundoff_le_min_and_isFloat p hp a b ha hb).2 _ (isFloat_fl hp _)
    fun _ hf => abs_fl_sub_le_of_isFloat hp _ hf).2

end CSLibExtTest.Algorithms.Lean.Numerical.SumRoundoffTests
