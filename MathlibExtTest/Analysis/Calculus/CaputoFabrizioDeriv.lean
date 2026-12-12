/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.CaputoFabrizioDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Caputo–Fabrizio derivative checks

Focused checks for `MathlibExt.Analysis.Calculus.CaputoFabrizioDeriv`: the derivative vanishes at
its lower terminal and on constants; at order `0`, where the kernel is `1`, the derivative of the
identity is `M (t - a)`; and at order `1/2`, where the kernel is `exp (-(t - τ))`, it is
`2 M (1 - exp (-(t - a)))`.

These are elaboration and non-vacuity checks, not new results.
-/

namespace MathlibExtTest.Analysis.Calculus.CaputoFabrizioDeriv

open MetaMathlibExt

/-- The derivative vanishes at the lower terminal. -/
example (M α a : ℝ) (u : ℝ → ℝ) : caputoFabrizioDeriv M α a u a = 0 :=
  caputoFabrizioDeriv_self M α a u

/-- A constant function has derivative `0` at every time. -/
example (M α a t : ℝ) : caputoFabrizioDeriv M α a (fun _ => (2 : ℝ)) t = 0 := by
  simp

/-- At order `0` the kernel is `1`, so the derivative of the identity is `M (t - a)`. -/
example (M a t : ℝ) : caputoFabrizioDeriv M 0 a (fun τ => τ) t = M * (t - a) := by
  simp [caputoFabrizioDeriv]

/-- At order `1/2` the kernel is `exp (-(t - τ))`, so the derivative of the identity is
`2 M (1 - exp (-(t - a)))`. -/
example (M a t : ℝ) :
    caputoFabrizioDeriv M (1 / 2) a (fun τ => τ) t = 2 * M * (1 - Real.exp (-(t - a))) := by
  have hk : ∀ τ : ℝ, Real.exp (-(1 / 2 * (t - τ) / (1 - 1 / 2))) = Real.exp (τ - t) := by
    intro τ
    congr 1
    ring
  simp only [caputoFabrizioDeriv, deriv_id'', one_mul, hk]
  rw [intervalIntegral.integral_comp_sub_right Real.exp t, integral_exp, sub_self, Real.exp_zero,
    neg_sub]
  ring

end MathlibExtTest.Analysis.Calculus.CaputoFabrizioDeriv
