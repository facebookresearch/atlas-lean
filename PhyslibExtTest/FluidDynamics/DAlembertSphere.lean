/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.DAlembertSphere
import Mathlib.Tactic.NormNum

open FluidDynamics.SpherePotentialFlow
open scoped InnerProductSpace

namespace PhyslibExtTest.FluidDynamics.DAlembertSphere

/-- The flow stops at the front stagnation point `θ = 0` of the sphere. -/
example {U R : ℝ} (hU : 0 < U) (hR : 0 < R) (α : ℝ) :
    ‖Space.grad (potential U R) (sphericalPoint R 0 α)‖ = 0 := by
  simp [norm_grad_potential_sphericalPoint hU hR]

/-- The speed at the top of the sphere, `θ = π / 2`, is `3 * U / 2`. -/
example {U R : ℝ} (hU : 0 < U) (hR : 0 < R) (α : ℝ) :
    ‖Space.grad (potential U R) (sphericalPoint R (Real.pi / 2) α)‖ = 3 * U / 2 := by
  simp [norm_grad_potential_sphericalPoint hU hR]

/-- The pressure at the top of the sphere is `P_inf - 5 * ρ * U ^ 2 / 8`. -/
example (ρ U P_inf : ℝ) {R : ℝ} (hR : 0 < R) (α : ℝ) :
    pressure ρ U P_inf R (sphericalPoint R (Real.pi / 2) α) = P_inf - 5 * ρ * U ^ 2 / 8 := by
  rw [pressure_sphericalPoint ρ U P_inf hR]
  simp
  ring

/-- The pressure at the stagnation point `θ = 0` is `P_inf + ρ * U ^ 2 / 2`. -/
example (ρ U P_inf : ℝ) {R : ℝ} (hR : 0 < R) (α : ℝ) :
    pressure ρ U P_inf R (sphericalPoint R 0 α) = P_inf + ρ * U ^ 2 / 2 := by
  rw [pressure_sphericalPoint ρ U P_inf hR]
  simp

/-- On the axis at twice the radius, the radial velocity is `7 * U / 8`. -/
example {U R : ℝ} (hR : 0 < R) (α : ℝ) :
    ⟪Space.grad (potential U R) (sphericalPoint (2 * R) 0 α), radialUnit 0 α⟫_ℝ =
      7 * U / 8 := by
  rw [inner_grad_potential_radialUnit U R (by positivity)]
  field_simp
  norm_num
  ring

/-- The velocity has zero divergence and zero curl at a point outside the sphere. -/
example (U R : ℝ) :
    Space.div (Space.grad (potential U R)) (sphericalPoint 1 0 0) = 0 ∧
      Space.curl (Space.grad (potential U R)) (sphericalPoint 1 0 0) = 0 :=
  ⟨div_grad_potential U R (sphericalPoint_ne_zero one_pos 0 0),
    curl_grad_potential U R (sphericalPoint_ne_zero one_pos 0 0)⟩

/-- The radial unit vector on the equator `θ = π / 2` integrates to zero over the azimuth. -/
example : ∫ α in (0 : ℝ)..(2 * Real.pi), radialUnit (Real.pi / 2) α = 0 := by
  simp [integral_radialUnit]

/-- The main theorem applies to concrete data and yields the vanishing pressure force. -/
example :
    -(∫ θ in (0 : ℝ)..Real.pi, ∫ α in (0 : ℝ)..(2 * Real.pi),
      (pressure 2 3 5 1 (sphericalPoint 1 θ α) * 1 ^ 2 * Real.sin θ) •
        ((1 : ℝ)⁻¹ • Space.basis.repr (sphericalPoint 1 θ α))) = 0 :=
  (WantedExt.Physics.dAlembert_sphere (R := 1) (U := 3) (ρ := 2) (P_inf := 5)
    one_pos (by norm_num) (by norm_num)).2.2.2.2.2.2.2

end PhyslibExtTest.FluidDynamics.DAlembertSphere
