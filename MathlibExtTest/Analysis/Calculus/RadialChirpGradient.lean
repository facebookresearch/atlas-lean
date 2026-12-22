/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.RadialChirpGradient
import Mathlib.Analysis.InnerProductSpace.PiL2

open Real Set RadialChirpGradient
open scoped ContDiff

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def planar (x : Plane) : ℝ := if x = 0 then 0 else
  (x 0 ^ 2 + x 1 ^ 2) * sin ((x 0 ^ 2 + x 1 ^ 2)⁻¹)

private theorem planar_eq : planar = fun x : Plane => ‖x‖ ^ 2 * sin ((‖x‖ ^ 2)⁻¹) := by
  funext x; by_cases h : x = 0
  · simp [planar, h]
  · simp [planar, h, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

-- The original coordinate formula and assigned origin value from Lebl II, Exercise 8.4.1.
example : planar 0 = 0 ∧ HasFDerivAt planar (0 : Plane →L[ℝ] ℝ) 0 ∧
    ¬ ContDiffAt ℝ 1 planar 0 := by
  rw [planar_eq]
  exact ⟨by simp, by simpa using derivative (0 : Plane),
    (gradient_image (E := Plane) zero_lt_one).2.2⟩

-- Away from the origin the function is smooth. Its gradient attains a prescribed, nonradial-axis
-- target on every punctured ball, not just as a limit.
example (ε : ℝ) (hε : 0 < ε) (p : Plane) (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ planar p ∧ ∃ x : Plane, x ≠ 0 ∧ ‖x‖ < ε ∧ gradient planar x = !₂[3, -4] := by
  rw [planar_eq]
  obtain ⟨h, hs, _⟩ := gradient_image (E := Plane) hε
  refine ⟨hs p hp, ?_⟩
  obtain ⟨x, hx, he⟩ := Set.eq_univ_iff_forall.mp h !₂[3, -4]
  exact ⟨x, by simpa using hx.2, by simpa [Metric.mem_ball] using hx.1, he⟩

-- At unit radius the off-center formula gives a specific radial derivative on the line.
example : deriv (fun x : ℝ => x ^ 2 * sin ((x ^ 2)⁻¹)) 1 = 2 * (sin 1 - cos 1) := by
  simpa [smul_apply, Real.norm_eq_abs, sq_abs] using (derivative (1 : ℝ)).hasDerivAt.deriv

-- On the positive real ray the ordinary derivative assumes every signed value arbitrarily close
-- to zero, although the derivative at zero is zero.
example (k ε : ℝ) (hε : 0 < ε) : ∃ r ∈ Ioo 0 ε,
    deriv (fun x : ℝ => x ^ 2 * sin ((x ^ 2)⁻¹)) r = k := by
  obtain ⟨r, hr, h⟩ := ray_surjective (1 : ℝ) (by simp) k hε
  refine ⟨r, hr, ?_⟩
  simpa [gradient_eq_deriv', smul_eq_mul, Real.norm_eq_abs, sq_abs] using h
