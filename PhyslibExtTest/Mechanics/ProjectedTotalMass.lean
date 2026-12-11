/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Mechanics.ProjectedTotalMass

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `PhyslibExt.Mechanics.ProjectedTotalMass`

A non-degenerate circular double-lined binary with `m₁ = 1`, `m₂ = 2`, `a₁ = 2`, `a₂ = 1`
(balance `1 * 2 = 2 * 1`) and `G = 1`, for every relative position and velocity satisfying the
circular-orbit premises:

* at inclination `i = π / 4`: the period and both semiamplitudes are positive, the period law
  holds, the mass ratio is `2 / 1 = K₁ / K₂`, the projected-total-mass identity holds, and the
  projected mass is a lower bound on the total mass;
* edge-on (`i = π / 2`): the projected mass attains the total mass `1 + 2`;
* corollary: the semiamplitudes satisfy `K₁ = 2 * K₂`.
-/

@[expose] public section

namespace PhyslibExtTest.Mechanics.ProjectedTotalMass

open Real

-- Positivity of the period and both semiamplitudes at `i = π / 4`.
example (r v : ℝ → ℂ) (t : ℝ)
    (hOrbit : OrbitalPorts.IsCircularOrbit (1 * (1 + 2)) (2 + 1) r v) :
    0 < 2 * π * (2 + 1) / ‖v t‖ ∧
      0 < 2 * π * 2 * sin (π / 4) / (2 * π * (2 + 1) / ‖v t‖) ∧
      0 < 2 * π * 1 * sin (π / 4) / (2 * π * (2 + 1) / ‖v t‖) := by
  obtain ⟨hP, hK₁, hK₂, -, -, -, -, -⟩ :=
    PhyslibExt.Physics.projected_total_mass_circular_double_lined_binary
      (m₁ := 1) (m₂ := 2) (G := 1) (a₁ := 2) (a₂ := 1) (i := π / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) r v hOrbit t (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  exact ⟨hP, hK₁, hK₂⟩

-- The period law at `i = π / 4`.
example (r v : ℝ → ℂ) (t : ℝ)
    (hOrbit : OrbitalPorts.IsCircularOrbit (1 * (1 + 2)) (2 + 1) r v) :
    (2 * π * (2 + 1) / ‖v t‖) ^ 2
      = 4 * π ^ 2 * (2 + 1) ^ 3 / (1 * (1 + 2)) := by
  obtain ⟨-, -, -, hP2, -, -, -, -⟩ :=
    PhyslibExt.Physics.projected_total_mass_circular_double_lined_binary
      (m₁ := 1) (m₂ := 2) (G := 1) (a₁ := 2) (a₂ := 1) (i := π / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) r v hOrbit t (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  exact hP2

-- The mass ratio `2 / 1 = K₁ / K₂` at `i = π / 4`.
example (r v : ℝ → ℂ) (t : ℝ)
    (hOrbit : OrbitalPorts.IsCircularOrbit (1 * (1 + 2)) (2 + 1) r v) :
    (2 : ℝ) / 1 = (2 * π * 2 * sin (π / 4) / (2 * π * (2 + 1) / ‖v t‖)) /
      (2 * π * 1 * sin (π / 4) / (2 * π * (2 + 1) / ‖v t‖)) := by
  obtain ⟨-, -, -, -, hRatio, -, -, -⟩ :=
    PhyslibExt.Physics.projected_total_mass_circular_double_lined_binary
      (m₁ := 1) (m₂ := 2) (G := 1) (a₁ := 2) (a₂ := 1) (i := π / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) r v hOrbit t (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  exact hRatio

-- The projected-total-mass identity at `i = π / 4`.
example (r v : ℝ → ℂ) (t : ℝ)
    (hOrbit : OrbitalPorts.IsCircularOrbit (1 * (1 + 2)) (2 + 1) r v) :
    (1 + 2) * sin (π / 4) ^ 3 = (2 * π * (2 + 1) / ‖v t‖) *
      ((2 * π * 2 * sin (π / 4) / (2 * π * (2 + 1) / ‖v t‖)) +
        (2 * π * 1 * sin (π / 4) / (2 * π * (2 + 1) / ‖v t‖))) ^ 3 / (2 * π * 1) := by
  obtain ⟨-, -, -, -, -, hProj, -, -⟩ :=
    PhyslibExt.Physics.projected_total_mass_circular_double_lined_binary
      (m₁ := 1) (m₂ := 2) (G := 1) (a₁ := 2) (a₂ := 1) (i := π / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) r v hOrbit t (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  exact hProj

-- The lower bound on total mass at `i = π / 4`.
example (r v : ℝ → ℂ) (t : ℝ)
    (hOrbit : OrbitalPorts.IsCircularOrbit (1 * (1 + 2)) (2 + 1) r v) :
    (2 * π * (2 + 1) / ‖v t‖) *
        ((2 * π * 2 * sin (π / 4) / (2 * π * (2 + 1) / ‖v t‖)) +
          (2 * π * 1 * sin (π / 4) / (2 * π * (2 + 1) / ‖v t‖))) ^ 3 / (2 * π * 1)
        ≤ 1 + 2 := by
  obtain ⟨-, -, -, -, -, -, hLe, -⟩ :=
    PhyslibExt.Physics.projected_total_mass_circular_double_lined_binary
      (m₁ := 1) (m₂ := 2) (G := 1) (a₁ := 2) (a₂ := 1) (i := π / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) r v hOrbit t (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  exact hLe

-- Edge-on (`i = π / 2`): the projected mass attains the total mass `1 + 2`.
example (r v : ℝ → ℂ) (t : ℝ)
    (hOrbit : OrbitalPorts.IsCircularOrbit (1 * (1 + 2)) (2 + 1) r v) :
    (2 * π * (2 + 1) / ‖v t‖) *
        ((2 * π * 2 * sin (π / 2) / (2 * π * (2 + 1) / ‖v t‖)) +
          (2 * π * 1 * sin (π / 2) / (2 * π * (2 + 1) / ‖v t‖))) ^ 3 / (2 * π * 1)
        = 1 + 2 := by
  obtain ⟨-, -, -, -, -, -, -, hEdge⟩ :=
    PhyslibExt.Physics.projected_total_mass_circular_double_lined_binary
      (m₁ := 1) (m₂ := 2) (G := 1) (a₁ := 2) (a₂ := 1) (i := π / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) r v hOrbit t (by linarith [Real.pi_pos]) le_rfl
  exact hEdge rfl

-- Corollary: on the fixture the mass ratio gives `K₁ = 2 * K₂`.
example (r v : ℝ → ℂ) (t : ℝ)
    (hOrbit : OrbitalPorts.IsCircularOrbit (1 * (1 + 2)) (2 + 1) r v) :
    (2 * π * 2 * sin (π / 4) / (2 * π * (2 + 1) / ‖v t‖)) =
      2 * (2 * π * 1 * sin (π / 4) / (2 * π * (2 + 1) / ‖v t‖)) := by
  obtain ⟨-, -, hK₂, -, hRatio, -, -, -⟩ :=
    PhyslibExt.Physics.projected_total_mass_circular_double_lined_binary
      (m₁ := 1) (m₂ := 2) (G := 1) (a₁ := 2) (a₂ := 1) (i := π / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) r v hOrbit t (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have hK₂ne : (2 * π * 1 * sin (π / 4) / (2 * π * (2 + 1) / ‖v t‖)) ≠ 0 :=
    ne_of_gt hK₂
  rw [eq_div_iff hK₂ne] at hRatio
  simpa using hRatio.symm

end PhyslibExtTest.Mechanics.ProjectedTotalMass
