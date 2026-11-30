/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Analysis.ODE.HeatMode
import MathlibExt.Analysis.PDE.DirichletHeatMode

/-! # Tests for the single-mode Dirichlet heat solution -/

open MathlibExt.Analysis.PDE

-- Read the unit-interval formula independently against the pre-existing unit-mode API.
example (κ t x : ℝ) :
    let u := fun s y : ℝ => Real.exp ((-κ * Real.pi ^ 2 / (1 : ℝ) ^ 2) * s) *
      Real.sin (Real.pi * y / 1)
    deriv (fun s => u s x) t = κ * iteratedDeriv 2 (u t) x ∧
      u t 0 = 0 ∧ u t 1 = 0 ∧ u 0 x = Real.sin (Real.pi * x) := by
  dsimp only
  simpa only [one_pow, div_one] using
    ⟨EarthScience.heat_mode_satisfies_heat_eq (κ := κ) (t := t) (x := x),
      EarthScience.heat_mode_boundary_initial (κ := κ) (t := t) (x := x)⟩

local notation "u₂" => (fun t x : ℝ =>
  Real.exp ((-3 * Real.pi ^ 2 / (2 : ℝ) ^ 2) * t) * Real.sin (Real.pi * x / 2))

-- For κ = 3 and ℓ = 2, the two boundary values are zero and the initial midpoint value is one.
example : u₂ 1 0 = 0 ∧ u₂ 1 2 = 0 ∧ u₂ 0 1 = 1 := by
  norm_num [Real.sin_pi, Real.sin_pi_div_two]

-- At the initial midpoint, uₜ = -3π²/4 and uₓₓ = -π²/4, computed independently.
example : deriv (fun t => u₂ t 1) 0 = -3 * Real.pi ^ 2 / 4 ∧
    iteratedDeriv 2 (u₂ 0) 1 = -(Real.pi ^ 2) / 4 := by
  constructor
  · have h := ((hasDerivAt_id' (0 : ℝ)).const_mul (-3 * Real.pi ^ 2 / 4)).exp
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sin_pi_div_two] using h.deriv
  · have hsin : iteratedDeriv 2 Real.sin = -Real.sin := by
      simpa using Real.iteratedDeriv_even_sin 1
    have hscale : (fun x : ℝ => Real.sin (Real.pi * x / 2)) =
        fun x => Real.sin ((Real.pi / 2) * x) := by
      funext x
      congr 1
      ring
    simp only [mul_zero, Real.exp_zero, one_mul, hscale,
      iteratedDeriv_comp_const_mul (n := 2) Real.contDiff_sin, hsin, mul_one,
      Pi.neg_apply, Real.sin_pi_div_two]
    ring

-- Omitting ℓ² from the time exponent gives the wrong derivative at this nonzero midpoint.
example : deriv (fun t : ℝ => Real.exp (-3 * Real.pi ^ 2 * t)) 0 ≠ -3 * Real.pi ^ 2 / 4 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).const_mul (-3 * Real.pi ^ 2)).exp
  rw [h.deriv]
  norm_num
  linarith [pow_pos Real.pi_pos 2]

-- A client can extract each clause for the explicit non-unit mode.
example : deriv (fun t => u₂ t 1) 0 = 3 * iteratedDeriv 2 (u₂ 0) 1 ∧
    (u₂ 1 0 = 0 ∧ u₂ 1 2 = 0) ∧ u₂ 0 1 = Real.sin (Real.pi * 1 / 2) := by
  have h := dirichlet_heat_single_mode 3 2 (by norm_num) (by norm_num)
  have hx : (1 : ℝ) ∈ Set.Icc 0 2 := by norm_num [Set.mem_Icc]
  exact ⟨h.1 0 le_rfl 1 hx, h.2.1 1 zero_le_one, h.2.2 1 hx⟩
