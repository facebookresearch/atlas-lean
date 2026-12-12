/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Asymptotics.ExponentialTracking
import Mathlib.Tactic.Positivity

/-! # Exponential convergence with distinct coordinate rates -/

open Asymptotics

example : ExpConverges (fun t i => Real.exp (-((((i : Fin 2) : ℕ) + 1 : ℝ) * t)))
    (fun _ => (0 : ℝ)) := by
  apply expConverges_pi_iff.2
  intro i
  refine ⟨1, one_pos, (i : ℕ) + 1, by positivity, ?_⟩
  intro t _
  simp only [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _), one_mul, le_refl]
