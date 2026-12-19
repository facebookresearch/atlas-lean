/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianPlaneWaveDamping
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

open ProbabilityTheory MeasureTheory Complex

example (u : ℝ) : (∫ z : ℝ, cexp (Complex.I * u * z) ∂gaussianReal 0 1) =
    cexp ((-(u^2)/2 : ℝ) : ℂ) := by
  have h := (gaussian_plane_wave_damping u 0).1 0 (by constructor <;> norm_num)
  simpa using h

-- Negative correlation `r = -1/2`: damping `-3u²/8` and phase `-ux/2`, with its sign.
example (u x : ℝ) : (∫ z : ℝ, cexp (Complex.I * u *
      (((-1/2 : ℝ)*x + Real.sqrt (1-(-1/2 : ℝ)^2)*z : ℝ) : ℂ)) ∂gaussianReal 0 1) =
    cexp (-3*(u:ℂ)^2/8 - Complex.I*u*x/2) := by
  refine ((gaussian_plane_wave_damping u x).1 (-1/2) (by constructor <;> norm_num)).trans ?_
  dsimp only; congr 1; push_cast; ring

-- `r = 1`: no noise, the plane wave is unchanged.
example (u x : ℝ) : (∫ z : ℝ, cexp (Complex.I * u *
      (((1 : ℝ)*x + Real.sqrt (1-(1 : ℝ)^2)*z : ℝ) : ℂ)) ∂gaussianReal 0 1) =
    cexp (Complex.I*u*x) := by
  refine ((gaussian_plane_wave_damping u x).1 1 (by constructor <;> norm_num)).trans ?_
  dsimp only; congr 1; push_cast; ring

-- `r = -1`: no noise, the plane wave is reflected.
example (u x : ℝ) : (∫ z : ℝ, cexp (Complex.I * u *
      (((-1 : ℝ)*x + Real.sqrt (1-(-1 : ℝ)^2)*z : ℝ) : ℂ)) ∂gaussianReal 0 1) =
    cexp (-(Complex.I*u*x)) := by
  refine ((gaussian_plane_wave_damping u x).1 (-1) (by constructor <;> norm_num)).trans ?_
  dsimp only; congr 1; push_cast; ring

-- Time `t = log 2`, so `r = 1/2`: damping `-3u²/8` (squared factor) and phase `+ux/2` (linear).
example (u x : ℝ) : (∫ z : ℝ, cexp (Complex.I * u *
      ((Real.exp (-Real.log 2)*x + Real.sqrt (1-Real.exp (-Real.log 2)^2)*z : ℝ) : ℂ))
        ∂gaussianReal 0 1) =
    cexp (-3*(u:ℂ)^2/8 + Complex.I*u*x/2) := by
  have h2 : Real.exp (-Real.log 2) = 1/2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  refine ((gaussian_plane_wave_damping u x).1 _ (by rw [h2]; constructor <;> norm_num)).trans ?_
  dsimp only; rw [h2]; congr 1; push_cast; ring

-- Right derivative at `t = 0`: `(-u² - iux) exp(iux)`.
example (u x : ℝ) :
    HasDerivWithinAt (fun s : ℝ => ∫ z : ℝ, cexp (Complex.I * u *
        ((Real.exp (-s)*x + Real.sqrt (1-Real.exp (-s)^2)*z : ℝ) : ℂ)) ∂gaussianReal 0 1)
      ((-(u:ℂ)^2 - Complex.I*u*x) * cexp (Complex.I*u*x)) (Set.Ici 0) 0 := by
  have h := (gaussian_plane_wave_damping u x).2 0 le_rfl
  simp only [neg_zero, Real.exp_zero] at h
  convert h using 1
  congr 1
  · push_cast; ring
  · congr 1; push_cast; ring
