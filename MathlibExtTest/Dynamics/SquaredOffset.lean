/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.SquaredOffset
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Cubic contact and the local equilibrium count -/

@[expose] public section

open Set Filter Topology

example : iteratedDeriv 3 (fun x : ℝ => x ^ 2 - (x + x ^ 2 + 0) ^ 2) 0 = -12 := by
  have H := (SquaredOffset.derivatives_at_zero (f := fun x : ℝ => x ^ 2)
    (g := fun x => x + x ^ 2) (a := 0) (by fun_prop) (by fun_prop) (by norm_num)).2.2.1
  have D : deriv (fun x : ℝ => x + x ^ 2) 0 = 1 := by simp
  rw [H, D, iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  norm_num [iteratedDeriv_fun_id_zero, iteratedDeriv_fun_pow_zero, Nat.factorial]

-- The fold `d = -x²` and transverse branch `d = -x` have three nearby roots only below zero.
example : ∃ r ∈ Ioo (0 : ℝ) 1, ∀ᶠ d in 𝓝 (0 : ℝ),
    {x ∈ Ioo (-r) r | -(x ^ 2) = d ∨ -x = d}.ncard = if d < 0 then 3 else 1 := by
  apply Real.local_fiber_count_of_fold_crossing (p := fun x => -(x ^ 2)) (q := fun x => -x)
    (by norm_num) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
  · simp
  · have h : deriv (fun x : ℝ => -(x ^ 2)) = fun x => -2 * x := by
      funext x
      exact ((hasDerivAt_id x).pow 2).neg.deriv.trans (by dsimp; ring)
    rw [h]
    norm_num
  · norm_num
