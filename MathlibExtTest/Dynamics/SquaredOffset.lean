/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.SquaredOffset
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The cubic contribution of a curved graph with unit tangent -/

example : iteratedDeriv 3 (fun x : ℝ => x ^ 2 - (x + x ^ 2 + 0) ^ 2) 0 = -12 := by
  have H := (SquaredOffset.derivatives_at_zero (f := fun x : ℝ => x ^ 2)
    (g := fun x => x + x ^ 2) (a := 0) (by fun_prop) (by fun_prop) (by norm_num)).2.2.1
  have D : deriv (fun x : ℝ => x + x ^ 2) 0 = 1 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).pow 2)).deriv
  rw [H, D, iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  norm_num [iteratedDeriv_fun_id_zero, iteratedDeriv_fun_pow_zero, Nat.factorial]
