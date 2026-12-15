/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.ScalarConservativeEquation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for the scalar conservative equation

The harmonic oscillator `x'' + x = 0` (`f = id`, `V x = x ^ 2 / 2`) is solved by `sin`, with
velocity `cos`, and the energy `y ^ 2 / 2 + x ^ 2 / 2` is `1 / 2` along this solution. The equation
`x'' = -x + x ^ 2` of the source's first example (`f x = x - x ^ 2`) has exactly the equilibria
`(0, 0)` and `(1, 0)`.
-/

@[expose] public section

open Set
open MathlibExt.Dynamics.ScalarConservativeEquation

namespace MathlibExtTest.Dynamics.ScalarConservativeEquation

/-- `sin` solves `x'' + x = 0` at all times. -/
example : IsSolutionOn id univ Real.sin :=
  ⟨Real.cos, fun t _ => (Real.hasDerivAt_sin t).hasDerivWithinAt,
    fun t _ => by simpa using Real.hasDerivAt_cos t⟩

/-- The curve `(sin, cos)` solves `x' = y`, `y' = -x` at all times. -/
theorem isPhaseSolutionOn_sin_cos :
    IsPhaseSolutionOn id univ fun t => (Real.sin t, Real.cos t) :=
  isPhaseSolutionOn_iff.mpr
    ⟨fun t _ => (Real.hasDerivAt_sin t).hasDerivWithinAt,
      fun t _ => by simpa using Real.hasDerivAt_cos t⟩

/-- Solutions restrict to subsets of times: `(sin, cos)` solves the system on `[0, 1]`. -/
example : IsPhaseSolutionOn id (Icc 0 1) fun t => (Real.sin t, Real.cos t) :=
  IsIntegralCurveOn.mono isPhaseSolutionOn_sin_cos (subset_univ _)

/-- The identity `x t = t` is not a solution of `x'' + x = 0`: its velocity is the constant `1`,
whose derivative is `0`, not `-t`. -/
example : ¬ IsSolutionOn id univ fun t : ℝ => t := by
  rintro ⟨v, hx, hv⟩
  have hv1 : ∀ t, v t = 1 := fun t =>
    ((hx t (mem_univ t)).hasDerivAt Filter.univ_mem).unique (hasDerivAt_id t)
  have h0 : HasDerivAt v (-id 1) 1 :=
    (hv 1 (mem_univ 1)).hasDerivAt Filter.univ_mem
  have h1 : HasDerivAt v 0 1 := by
    have : v = fun _ => (1 : ℝ) := funext hv1
    rw [this]
    exact hasDerivAt_const 1 1
  have := h0.unique h1
  norm_num at this

/-- `x ^ 2 / 2` is an antiderivative of `id`. -/
theorem hasDerivAt_sq_div_two (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (id x) x := by
  simpa using (hasDerivAt_pow 2 x).div_const 2

/-- The energy `y ^ 2 / 2 + x ^ 2 / 2` is conserved along `(sin, cos)`. -/
example (s t : ℝ) :
    energy (fun x : ℝ => x ^ 2 / 2) (Real.sin s, Real.cos s) =
      energy (fun x : ℝ => x ^ 2 / 2) (Real.sin t, Real.cos t) :=
  energy_comp_eq_of_isPhaseSolutionOn_univ (f := id) (γ := fun t => (Real.sin t, Real.cos t))
    hasDerivAt_sq_div_two isPhaseSolutionOn_sin_cos s t

/-- The energy along `(sin, cos)` is `1 / 2`. -/
example (t : ℝ) : energy (fun x : ℝ => x ^ 2 / 2) (Real.sin t, Real.cos t) = 1 / 2 := by
  simp only [energy]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The equilibria of `x'' = -x + x ^ 2`, that is `f x = x - x ^ 2`, include `(0, 0)` and
`(1, 0)`. -/
example : IsEquilibrium (fun x : ℝ => x - x ^ 2) (0, 0) := by
  rw [isEquilibrium_iff]
  norm_num

example : IsEquilibrium (fun x : ℝ => x - x ^ 2) (1, 0) := by
  rw [isEquilibrium_iff]
  norm_num

/-- A state with nonzero velocity is not an equilibrium, and neither is a state off the zeros
of `f`. -/
example : ¬ IsEquilibrium (fun x : ℝ => x - x ^ 2) (0, 1) := by
  rw [isEquilibrium_iff]
  norm_num

example : ¬ IsEquilibrium (fun x : ℝ => x - x ^ 2) (2, 0) := by
  rw [isEquilibrium_iff]
  norm_num

end MathlibExtTest.Dynamics.ScalarConservativeEquation
