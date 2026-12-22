/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.TranscriticalCalciumNeuron
import Mathlib.Tactic.NormNum.RealSqrt

open Domains.Biology.Neuroscience.TranscriticalCalciumNeuron

-- Nonzero mixed curvature: the shear is necessary, and the discriminant is 9.
example : coordinates 2 1 (-4) (by norm_num) (by norm_num) (1, 2) = (4, 6) := by
  change (2 * 1 + 1 * 2, Real.sqrt (1 ^ 2 - -4 * 2) * 2) = ((4, 6) : ℝ × ℝ)
  norm_num

-- A positive recovery value gives a negative fast slope on the negative-voltage branch.
example : deriv (quadraticFast 3 0) (-3) < 0 := by
  rw [(quadraticLayer_crossing 3).2.2.deriv]
  norm_num

-- The same branch has the opposite fast slope on the other side of the crossing.
example : 0 < deriv (quadraticFast (-3) 0) 3 := by
  have h := (quadraticLayer_crossing (-3)).2.2.deriv
  norm_num at h
  rw [h]
  norm_num

-- The branches meet in a double fast root, not a hyperbolic equilibrium.
example : (∀ v, quadraticFast 0 0 v = 0 ↔ v = 0) ∧ deriv (quadraticFast 0 0) 0 = 0 := by
  obtain ⟨h, h', _⟩ := quadraticLayer_crossing 0
  exact ⟨by simpa using h, by simpa using h'.deriv⟩

-- At a negative-voltage equilibrium the fast eigenvalue is negative; the frozen one is zero.
example (μ : ℝ) :
    Module.End.HasEigenvalue
      (fderiv ℝ (fun z : ℝ × ℝ ↦ (quadraticFast z.2 0 z.1, (0 : ℝ))) (-3, 3)).toLinearMap μ ↔
      μ = 0 ∨ μ = -6 := by
  simpa only [show (2 : ℝ) * (-3) = -6 by norm_num] using
    quadraticLayer_hasEigenvalue_iff (-3) 3 0 μ

-- Below and above the fold in a fixed recovery slice, two roots give way to no roots.
example : quadraticFast 5 9 (-4) = 0 ∧ ∀ v, quadraticFast 1 2 v ≠ 0 := by
  refine ⟨by norm_num [quadraticFast], fun v h ↦ ?_⟩
  have hle := ((quadraticFast_eq_zero_iff 1 2 v).mp h).1
  norm_num at hle

-- A permitted cubic remainder bends the nullcline even at critical input.
example (t : ℝ) (ht : t ≠ 0) : quadraticFast t 0 t + t ^ 3 ≠ 0 := by
  simpa [quadraticFast] using pow_ne_zero 3 ht
