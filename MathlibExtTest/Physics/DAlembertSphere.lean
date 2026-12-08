/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.DAlembertSphere
import Mathlib.Tactic.NormNum

/-! # Tests of D'Alembert's paradox for a sphere

Positive radius, speed, and density are used to test exterior regularity and Euler,
spherical components, boundary impermeability, limits, surface pressure, and vector force.

Source: D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, §§2.3.2–2.3.3,
Eqs. (2.27)–(2.31), pp. 34–39; Cambridge University Press, Lectures on Theoretical Physics,
Volume 4. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace

namespace MathlibExtTest.Physics.DAlembertSphere

example :
    let potential : Space 3 → ℝ := fun x => 3 * (1 + (2 : ℝ) ^ 3 / (2 * ‖x‖ ^ 3)) * x 2
    let velocity : Space 3 → EuclideanSpace ℝ (Fin 3) := Space.grad potential
    let pressure : Space 3 → ℝ := fun x => 7 + 5 * (3 : ℝ) ^ 2 / 2 - 5 * ‖velocity x‖ ^ 2 / 2
    let radial : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun θ α =>
      WithLp.toLp 2 ![Real.sin θ * Real.cos α, Real.sin θ * Real.sin α, Real.cos θ]
    let polar : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun θ α =>
      WithLp.toLp 2 ![Real.cos θ * Real.cos α, Real.cos θ * Real.sin α, -Real.sin θ]
    let point : ℝ → ℝ → ℝ → Space 3 := fun r θ α => Space.basis.repr.symm (r • radial θ α)
    let exteriorPoint : Space 3 := (4 : ℝ) • Space.basis (2 : Fin 3)
    (ContDiffAt ℝ ∞ velocity exteriorPoint ∧ ContDiffAt ℝ ∞ pressure exteriorPoint ∧
      Space.div velocity exteriorPoint = 0 ∧ Space.curl velocity exteriorPoint = 0 ∧
      (5 : ℝ) • fderiv ℝ velocity exteriorPoint
        (Space.basis.repr.symm (velocity exteriorPoint)) = -Space.grad pressure exteriorPoint) ∧
    (potential (point 4 (Real.pi / 6) 0) = (51 : ℝ) / 4 * Real.cos (Real.pi / 6) ∧
      ⟪velocity (point 4 (Real.pi / 6) 0), radial (Real.pi / 6) 0⟫_ℝ =
        (21 : ℝ) / 8 * Real.cos (Real.pi / 6) ∧
      ⟪velocity (point 4 (Real.pi / 6) 0), polar (Real.pi / 6) 0⟫_ℝ = -((51 : ℝ) / 32)) ∧
    ⟪velocity ((2 : ℝ) • Space.basis (0 : Fin 3)),
      (2 : ℝ)⁻¹ • Space.basis.repr ((2 : ℝ) • Space.basis (0 : Fin 3))⟫_ℝ = 0 ∧
    (Tendsto velocity (comap (fun x : Space 3 => ‖x‖) atTop)
      (𝓝 ((3 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) ∧
      Tendsto pressure (comap (fun x : Space 3 => ‖x‖) atTop) (𝓝 7)) ∧
    (‖velocity (point 2 (Real.pi / 6) (Real.pi / 4))‖ = (9 : ℝ) / 4 ∧
      pressure (point 2 (Real.pi / 6) (Real.pi / 4)) = (539 : ℝ) / 32 ∧
      pressure (point 2 (Real.pi / 6) (Real.pi / 4)) =
        pressure (point 2 (Real.pi - Real.pi / 6) (Real.pi / 4))) ∧
    -(∫ θ in (0 : ℝ)..Real.pi, ∫ α in (0 : ℝ)..(2 * Real.pi),
      (pressure (point 2 θ α) * (2 : ℝ) ^ 2 * Real.sin θ) •
        ((2 : ℝ)⁻¹ • Space.basis.repr (point 2 θ α))) = 0 := by
  intro potential velocity pressure radial polar point exteriorPoint
  have h := MathlibExt.Physics.dAlembert_sphere (R := 2) (U := 3) (ρ := 5) (P_inf := 7)
    (by norm_num) (by norm_num) (by norm_num)
  have hθ : Real.pi / 6 ∈ Icc (0 : ℝ) Real.pi := by
    constructor <;> nlinarith [Real.pi_pos]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hx : (2 : ℝ) < ‖exteriorPoint‖ := by norm_num [exteriorPoint, norm_smul]
    obtain ⟨N, hN, hcl, hv, hp, hdc⟩ := h.1
    have hmem : exteriorPoint ∈ N := hcl (subset_closure hx)
    exact ⟨(hv _ hmem).contDiffAt (hN.mem_nhds hmem),
      (hp _ hmem).contDiffAt (hN.mem_nhds hmem), (hdc _ hmem).1, (hdc _ hmem).2, h.2.1 _ hx⟩
  · have hc := h.2.2.1 4 (Real.pi / 6) 0 (by norm_num) hθ
    change potential (point 4 (Real.pi / 6) 0) = _ ∧
      ⟪velocity (point 4 (Real.pi / 6) 0), radial (Real.pi / 6) 0⟫_ℝ = _ ∧
      ⟪velocity (point 4 (Real.pi / 6) 0), polar (Real.pi / 6) 0⟫_ℝ = _ at hc
    norm_num [Real.sin_pi_div_six] at hc
    simpa only [Real.cos_pi_div_six] using hc
  · exact h.2.2.2.1 _ (by norm_num [norm_smul])
  · exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · have hs := h.2.2.2.2.2.2.1 (Real.pi / 6) (Real.pi / 4) hθ
    change ‖velocity (point 2 (Real.pi / 6) (Real.pi / 4))‖ = _ ∧
      pressure (point 2 (Real.pi / 6) (Real.pi / 4)) = _ ∧
      pressure (point 2 (Real.pi / 6) (Real.pi / 4)) =
        pressure (point 2 (Real.pi - Real.pi / 6) (Real.pi / 4)) at hs
    norm_num [Real.sin_pi_div_six] at hs
    exact hs
  · exact h.2.2.2.2.2.2.2

end MathlibExtTest.Physics.DAlembertSphere
