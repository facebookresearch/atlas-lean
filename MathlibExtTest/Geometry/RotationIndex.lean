/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib
import MathlibExt.Geometry.RotationIndex

open Complex Set
open MathlibExt.Geometry.RotationIndex

-- The unit circle `t ↦ exp (i t)`, with the angle `t + π/2` of its velocity, is a simple closed
-- regular curve of period `2π`, so the rotation index theorem applies to it.

private theorem hasDerivAt_expI (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s * I)) (exp (t * I) * I) t := by
  have h := ((hasDerivAt_id t).ofReal_comp.mul_const I).cexp
  simpa using h

private theorem deriv_expI : deriv (fun s : ℝ => exp (s * I)) = fun t : ℝ => exp (t * I) * I :=
  funext fun t => (hasDerivAt_expI t).deriv

private theorem injOn_expI : InjOn (fun s : ℝ => exp (s * I)) (Ico 0 (2 * Real.pi)) := by
  intro s hs t ht hst
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hst
  have hre : s = t + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  have hpi := Real.pi_pos
  have h1 : (n : ℝ) < 1 := by
    by_contra h
    push Not at h
    nlinarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) < n := by
    by_contra h
    push Not at h
    nlinarith [hs.1, ht.2]
  have hn0 : n = 0 := by
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  simpa [hn0] using hre

private theorem isSimpleClosedCurve_expI :
    IsSimpleClosedCurve (fun s : ℝ => exp (s * I)) (2 * Real.pi) (fun t => t + Real.pi / 2) where
  pos := by positivity
  diff := fun t => (hasDerivAt_expI t).differentiableAt
  cont_deriv := by rw [deriv_expI]; fun_prop
  periodic := fun t => by
    simp only [ofReal_add, ofReal_mul, ofReal_ofNat, add_mul, Complex.exp_add]
    rw [show (2 : ℂ) * (Real.pi : ℂ) * I = 2 * Real.pi * I by ring, Complex.exp_two_pi_mul_I,
      mul_one]
  inj := injOn_expI
  cont := by fun_prop
  deriv_ne := fun t => by rw [deriv_expI]; exact mul_ne_zero (Complex.exp_ne_zero _) I_ne_zero
  deriv_eq := fun t => by
    rw [deriv_expI]
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, norm_I, mul_one, ofReal_one, one_mul,
      ofReal_add, ofReal_div, ofReal_ofNat, add_mul, Complex.exp_add]
    rw [show (Real.pi : ℂ) / 2 * I = (Real.pi / 2 : ℂ) * I by ring, Complex.exp_pi_div_two_mul_I]

-- The rotation index theorem applies to the unit circle.
example :
    (∀ t : ℝ, (t + 2 * Real.pi + Real.pi / 2) - (t + Real.pi / 2) = 2 * Real.pi) ∨
      (∀ t : ℝ, (t + 2 * Real.pi + Real.pi / 2) - (t + Real.pi / 2) = -(2 * Real.pi)) :=
  angle_add_period_sub isSimpleClosedCurve_expI
