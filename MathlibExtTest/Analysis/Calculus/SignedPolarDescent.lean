/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.SignedPolarDescent
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open SignedPolarDescent Complex Set Function
open scoped Real ContDiff

-- Dependence on the *signed* radius alone is periodic in angle but cannot descend to the plane.
example : ¬ ∃! g : ℂ → ℝ, ∀ r θ : ℝ, g (r * Complex.exp (θ * I)) = r := by
  intro h
  obtain ⟨-, -, hflip⟩ := (existsUnique_cartesian_iff (fun p => p.1)).mp h
  have hbad := hflip 1 0
  norm_num at hbad

-- Conversely a full turn, a sign change, and all representatives of zero preserve squared radius.
example : ∃! g : ℂ → ℝ, ∀ r θ : ℝ, g (r * Complex.exp (θ * I)) = r ^ 2 := by
  apply (existsUnique_cartesian_iff (fun p => p.1 ^ 2)).mpr
  exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => neg_sq _⟩

-- Use the same descended function at the origin, a negative-radius representative, and on the
-- principal argument's branch cut, where the original Cartesian function must still be smooth.
example : ∃ g : ℂ → ℝ, g 0 = 0 ∧ g (-2) = 4 ∧ ContDiffAt ℝ 2 g (-2) := by
  obtain ⟨g, hg, hc⟩ := exists_smooth_cartesian (k := 2) (φ := fun p => p.1 ^ 2)
    (by fun_prop) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => neg_sq _)
  refine ⟨g, by simpa using hg 0 π, by convert hg (-2) 0 using 1 <;> norm_num, ?_⟩
  exact hc.contDiffAt (isOpen_compl_singleton.mem_nhds (by norm_num))

-- Both inputs matter: r sin θ gives the same value for every signed lift on the branch cut.
example : ∃ g : ℂ → ℝ, (∀ r θ : ℝ, g (r * Complex.exp (θ * I)) = r * Real.sin θ) ∧
    g (-1) = 0 ∧ ContDiffAt ℝ 2 g (-1) := by
  obtain ⟨g, hg, hc⟩ := exists_smooth_cartesian (k := 2) (φ := fun p => p.1 * Real.sin p.2)
    (by fun_prop) (fun _ => by simp) (fun _ θ => by simp [Real.sin_add_two_pi])
    (fun _ _ => by simp [Real.sin_add_pi])
  refine ⟨g, hg, by simpa using hg (-1) 0, ?_⟩
  exact hc.contDiffAt (isOpen_compl_singleton.mem_nhds (by norm_num))
