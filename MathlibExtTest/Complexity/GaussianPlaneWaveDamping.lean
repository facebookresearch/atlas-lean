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
