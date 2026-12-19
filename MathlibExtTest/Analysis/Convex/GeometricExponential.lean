/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.GeometricExponential
import Mathlib.Tactic.NormNum

open GeometricExponential Real

-- Irreversible limit: the ratio parameter vanishes but the zeroth exponential still separates.
example {x y a b : ℝ} (hxy : x ≠ y) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    exp (a * x + b * y) < a * exp x + b * exp y := by
  simpa using exp_div_one_sub_mul_exp_lt_chord (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 0
    (k := 0) le_rfl (x := x) (y := y) (by simp) (by simp) ha hb hab (n := 0)
    (by norm_num) (by simpa using hxy)
