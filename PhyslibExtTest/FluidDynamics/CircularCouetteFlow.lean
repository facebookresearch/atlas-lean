/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.CircularCouetteFlow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for circular Couette flow

Differential rotation between radii one and two exercises smoothness, no slip, the steady
equations, uniqueness and torque throughout the closed annulus. Equal nonzero speeds exercise
rigid rotation.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books (2010), Sections 41-1 and 41-6, Eqs. (41.1)–(41.11),
https://www.feynmanlectures.caltech.edu/II_41.html.
-/

open Set
open scoped ContDiff

namespace MathlibExtTest.Physics.CircularCouetteFlow

private noncomputable def profile (r : ℝ) : ℝ := -(8 / 3) / (2 * r ^ 2) + 4 / 3

private noncomputable def radius (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

private noncomputable def annulus : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 1 < radius x ∧ radius x < 2}

private noncomputable def velocity (Ω : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Ω (radius x) • WithLp.toLp 2 ![-x 1, x 0, 0]

private def steady (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (P : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ContDiffOn ℝ 2 v annulus ∧ DifferentiableOn ℝ P annulus ∧
    ∀ x ∈ annulus,
      fderiv ℝ v x (v x) = -gradient P x + Laplacian.laplacian v x ∧
        (∑ i : Fin 3, (fderiv ℝ v x (EuclideanSpace.single i 1)) i) = 0

example : ContDiffOn ℝ ∞ profile (Icc 1 2) ∧ profile 1 = 0 ∧ profile 2 = 1 := by
  have h := MathlibExt.Physics.circular_couette_flow
    (a := 1) (b := 2) (ωa := 0) (ωb := 1) (η := 1) (ρ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs := h.1
  norm_num at hs
  refine ⟨hs, ?_, ?_⟩
  · convert h.2.1 using 1; norm_num [profile]
  · convert h.2.2.1 using 1; norm_num [profile]

example (p : ℝ → ℝ)
    (hp : ∀ r ∈ Ioo (1 : ℝ) 2, HasDerivAt p (r * profile r ^ 2) r) :
    ContDiffOn ℝ ∞ (velocity profile) annulus ∧
      ContDiffOn ℝ ∞ (p ∘ radius) annulus ∧ steady (velocity profile) (p ∘ radius) := by
  have h := MathlibExt.Physics.circular_couette_flow
    (a := 1) (b := 2) (ωa := 0) (ωb := 1) (η := 1) (ρ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp' : ∀ r ∈ Ioo (1 : ℝ) 2,
      HasDerivAt p (1 * r * (-(2 * 1 ^ 2 * 2 ^ 2 / (2 ^ 2 - 1 ^ 2) * (1 - 0)) /
        (2 * r ^ 2) + (2 ^ 2 * 1 - 1 ^ 2 * 0) / (2 ^ 2 - 1 ^ 2)) ^ 2) r := by
    intro r hr
    convert hp r hr using 1; norm_num [profile]
  have hs := h.2.2.2.1 p hp'
  norm_num at hs
  simpa [velocity, radius, annulus, steady, profile] using! hs

example (Ω : ℝ → ℝ) (P : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hΩ : ContDiffOn ℝ 2 Ω (Icc 1 2)) (hΩa : Ω 1 = 0) (hΩb : Ω 2 = 1)
    (hsteady : steady (velocity Ω) P) : EqOn Ω profile (Icc 1 2) := by
  have h := MathlibExt.Physics.circular_couette_flow
    (a := 1) (b := 2) (ωa := 0) (ωb := 1) (η := 1) (ρ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs := h.2.2.2.2.1 Ω P hΩ hΩa hΩb
  have hs' := hs (by simpa only [steady, velocity, radius, annulus, one_smul] using! hsteady)
  norm_num at hs'
  exact hs'

example : EqOn (fun s : ℝ =>
    -(2 * 1 ^ 2 * 2 ^ 2 / (2 ^ 2 - 1 ^ 2) * (2 - 2)) / (2 * s ^ 2) +
      (2 ^ 2 * 2 - 1 ^ 2 * 2) / (2 ^ 2 - 1 ^ 2)) (fun _ => 2) (Icc 1 2) := by
  have h := MathlibExt.Physics.circular_couette_flow
    (a := 1) (b := 2) (ωa := 2) (ωb := 2) (η := 1) (ρ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (h.2.2.2.2.2.2 rfl).1

example (l r : ℝ) (hr : r ∈ Icc (1 : ℝ) 2) :
    2 * Real.pi * l * r ^ 3 * derivWithin profile (Icc 1 2) r = 16 * Real.pi * l / 3 := by
  have h := MathlibExt.Physics.circular_couette_flow
    (a := 1) (b := 2) (ωa := 0) (ωb := 1) (η := 1) (ρ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ht := h.2.2.2.2.2.1 l r hr
  norm_num at ht
  change 2 * Real.pi * l * r ^ 3 *
    derivWithin (fun s : ℝ => -(8 / 3) / (2 * s ^ 2) + 4 / 3) (Icc 1 2) r =
      16 * Real.pi * l / 3
  rw [ht]
  ring

example (l r : ℝ) (hr : r ∈ Icc (1 : ℝ) 2) :
    2 * Real.pi * l * r ^ 3 *
      derivWithin (fun s : ℝ =>
        -(2 * 1 ^ 2 * 2 ^ 2 / (2 ^ 2 - 1 ^ 2) * (2 - 2)) / (2 * s ^ 2) +
          (2 ^ 2 * 2 - 1 ^ 2 * 2) / (2 ^ 2 - 1 ^ 2)) (Icc 1 2) r = 0 := by
  have h := MathlibExt.Physics.circular_couette_flow
    (a := 1) (b := 2) (ωa := 2) (ωb := 2) (η := 1) (ρ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa only [mul_one] using h.2.2.2.2.2.2 rfl |>.2 l r hr

end MathlibExtTest.Physics.CircularCouetteFlow
