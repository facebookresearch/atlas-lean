/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.PeriodicUpwindDiffusion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
open MathlibExt.Analysis.Numerical

-- With two nodes, the left and right neighbours are the same. At the diffusion CFL limit
-- the entire value at the other node is copied, rather than either occurrence being discarded.
example (v : ZMod 2 → ℝ) : periodicUpwindDiffusionStep 0 (1 / 2) v 0 = v 1 := by
  have h : (0 : ZMod 2) - 1 = 1 := by decide
  rw [periodicUpwindDiffusionStep, h, zero_add]
  norm_num
  ring

-- Positive advection and positive diffusion on a three-node grid: node two sees node zero
-- on its right even though the old values at nodes one and two are both zero.
example :
    periodicUpwindDiffusionStep (1 / 3) (1 / 3)
      (fun j : ZMod 3 => if j = 0 then 9 else 0) 2 = 3 := by
  have hright : (2 : ZMod 3) + 1 = 0 := by decide
  have hleft : (2 : ZMod 3) - 1 = 1 := by decide
  have hzero : (2 : ZMod 3) ≠ 0 := by decide
  have hone : (1 : ZMod 3) ≠ 0 := by decide
  rw [periodicUpwindDiffusionStep, hright, hleft]
  norm_num [hzero, hone]

-- The coefficients can be negative outside the CFL region, but total mass is still conserved.
example (v : ZMod 3 → ℝ) :
    ∑ j, periodicUpwindDiffusionStep 1 1 v j = ∑ j, v j :=
  sum_periodicUpwindDiffusionStep 1 1 v

-- With both transport and diffusion present, a constant exact solution has zero derivative
-- bounds. The full error theorem forces the numerical states to agree at time two steps later.
example (v : ℕ → ZMod 2 → ℝ)
    (hstep : ∀ n, v (n + 1) = periodicUpwindDiffusionStep (1 / 4) (1 / 4) (v n))
    (hinit : v 0 = fun _ => 3) : v 2 = fun _ => 3 := by
  have h := periodic_upwind_diffusion_scheme (N := 2) (ℓ := 2) (T := 1)
    (dx := 1) (dt := 1 / 4) (a := 1) (D := 1) (Btt := 0) (Bxx := 0) (B4 := 0) (ε₀ := 0)
    (u := fun _ _ => 3) (v := v) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro _ _ _; rfl) (by intro _; exact contDiff_const.contDiffOn)
    (by intro _ _; exact contDiff_const) (by intros; norm_num [iteratedDeriv_const])
    (by intros; norm_num [iteratedDerivWithin_const])
    (by intros; norm_num [iteratedDeriv_const]) (by intros; norm_num [iteratedDeriv_const])
  have hg := (h (by norm_num) (by intro n _; simpa using hstep n)
    (by simp [hinit])).2.2.2.2 2 (by norm_num)
  have he : ‖v 2 - (fun _ : ZMod 2 => (3 : ℝ))‖ ≤ 0 := by simpa using hg
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
