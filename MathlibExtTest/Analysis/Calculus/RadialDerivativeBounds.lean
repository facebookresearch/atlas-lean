/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.RadialDerivativeBounds
import Mathlib.Analysis.Calculus.Deriv.Mul

open RadialDerivative Set

-- Both orientations of a real line give the sharp absolute increment bound for the identity.
example (x : ℝ) : |x - 0| ≤ 1 * ‖x‖ := by
  have hd (u : ℝ) : ∀ t : ℝ, HasDerivAt (fun s : ℝ => id (s • u)) u t := fun t => by
    simpa using (hasDerivAt_id t).mul_const u
  exact (continuousAt_zero_of_radial_bound (f := id) (M := 1)
    (fun u _ t => (hd u t).differentiableAt) (fun u hu t => by
      rw [(hd u t).deriv]; exact (le_abs_self u).trans hu.le)).1 x

-- The vertical direction is in the zero class, but a nonvertical rational slope need not be.
private lemma at_slope_two : exampleFun (1,2) = 2 := by
  norm_num [exampleFun, Irrational]
  exact ⟨(2 : ℚ), by norm_num⟩

example : exampleFun (0,1) = 0 ∧ exampleFun (1,2) = 2 :=
  ⟨by norm_num [exampleFun], at_slope_two⟩

-- Running time backwards still gives a genuine derivative on a rational line.
example : HasDerivAt (fun s : ℝ => exampleFun (s • ((1,2) : ℝ × ℝ))) 2 (-3) := by
  simpa only [at_slope_two] using (example_radial_deriv (1,2) (-3)).1

-- Forward and reverse uses of the continuity characterization, including a vertical point
-- at which the function itself is zero but is not continuous.
example : ContinuousAt exampleFun (0 : ℝ × ℝ) := (example_continuousAt_iff _).mpr rfl
example : ¬ContinuousAt exampleFun (0,1) := fun hc => by
  have H := (example_continuousAt_iff _).mp hc
  norm_num [Prod.ext_iff] at H
