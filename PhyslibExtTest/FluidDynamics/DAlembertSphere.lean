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

/-- The flow stops at the stagnation point `θ = 0` of the sphere, on the positive `e_z` axis. -/
example {U R : ℝ} (hU : 0 < U) (hR : 0 < R) (α : ℝ) :
    ‖Space.grad (potential U R) (sphericalPoint R 0 α)‖ = 0 := by
  have h := ((dAlembert_sphere_general (ρ := 1) (P_inf := 0) hR hU).2.2.2.2.2.2.1 0 α
    ⟨le_rfl, Real.pi_pos.le⟩).1
  exact h.trans (by simp)

/-- The speed on the equator of the sphere, `θ = π / 2`, is `3 * U / 2`. -/
example {U R : ℝ} (hU : 0 < U) (hR : 0 < R) (α : ℝ) :
    ‖Space.grad (potential U R) (sphericalPoint R (Real.pi / 2) α)‖ = 3 * U / 2 := by
  have h := ((dAlembert_sphere_general (ρ := 1) (P_inf := 0) hR hU).2.2.2.2.2.2.1 (Real.pi / 2)
    α ⟨by positivity, by linarith [Real.pi_pos]⟩).1
  exact h.trans (by simp)

/-- The pressure on the equator of the sphere, `θ = π / 2`, is `P_inf - 5 * ρ * U ^ 2 / 8`. -/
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

/-- On the positive `e_z` axis at twice the radius, the radial velocity is `7 * U / 8`. -/
example {U R : ℝ} (hU : 0 < U) (hR : 0 < R) (α : ℝ) :
    ⟪Space.grad (potential U R) (sphericalPoint (2 * R) 0 α), radialUnit 0 α⟫_ℝ =
      7 * U / 8 := by
  have h := ((dAlembert_sphere_general (ρ := 1) (P_inf := 0) hR hU).2.2.1 (2 * R) 0 α
    (by linarith) ⟨le_rfl, Real.pi_pos.le⟩).2.1
  refine h.trans ?_
  field_simp
  norm_num

/-- At every point other than the origin, the velocity has zero divergence and zero curl, and
with the Bernoulli pressure it satisfies the steady Euler momentum equation. -/
example (ρ U P_inf R : ℝ) (x : Space 3) (hx : x ≠ 0) :
    Space.div (Space.grad (potential U R)) x = 0 ∧
      Space.curl (Space.grad (potential U R)) x = 0 ∧
      ρ • fderiv ℝ (Space.grad (potential U R)) x
          (Space.basis.repr.symm (Space.grad (potential U R) x)) =
        -Space.grad (pressure ρ U P_inf R) x :=
  ⟨div_grad_potential U R hx, curl_grad_potential U R hx, euler ρ U P_inf R hx⟩

/-- The general theorem also covers a negative density: the pressure force still vanishes. -/
example :
    -(∫ θ in (0 : ℝ)..Real.pi, ∫ α in (0 : ℝ)..(2 * Real.pi),
      (pressure (-1) 3 5 1 (sphericalPoint 1 θ α) * 1 ^ 2 * Real.sin θ) •
        ((1 : ℝ)⁻¹ • Space.basis.repr (sphericalPoint 1 θ α))) = 0 :=
  (dAlembert_sphere_general (R := 1) (U := 3) (ρ := -1) (P_inf := 5)
    one_pos (by norm_num)).2.2.2.2.2.2.2

/-- The source-shaped theorem applies to concrete data and yields the vanishing pressure force. -/
example :
    -(∫ θ in (0 : ℝ)..Real.pi, ∫ α in (0 : ℝ)..(2 * Real.pi),
      (pressure 2 3 5 1 (sphericalPoint 1 θ α) * 1 ^ 2 * Real.sin θ) •
        ((1 : ℝ)⁻¹ • Space.basis.repr (sphericalPoint 1 θ α))) = 0 :=
  (WantedExt.Physics.dAlembert_sphere (R := 1) (U := 3) (ρ := 2) (P_inf := 5)
    one_pos (by norm_num) (by norm_num)).2.2.2.2.2.2.2

end PhyslibExtTest.FluidDynamics.DAlembertSphere
