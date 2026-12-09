/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Electromagnetism.LangevinOrientationPolarization

import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Tests for orientation polarization

With molecular density `2`, dipole magnitude `3`, Boltzmann constant `2`, temperature `3`,
and vacuum permittivity `5`, the dimensionless field is `E / 2` and the linear polarization
coefficient is `1`. The tests cover zero and nonzero averages, the removable singularity,
oddness, bounds, saturation, the cubic remainders, and susceptibility.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 11-3, Eqs. (11.14)–(11.21). P. Langevin,
*Sur la théorie du magnétisme*, J. Phys. Théor. Appl. 4 (1905), 678–693, is cited for attribution
and was not consulted.
-/

open Asymptotics Filter Topology Set MeasureTheory Real

namespace MathlibExtTest.Physics.LangevinOrientationPolarization

private noncomputable def average (E : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..π, cos θ * exp (E / 2 * cos θ) * sin θ) /
    ∫ θ in (0 : ℝ)..π, exp (E / 2 * cos θ) * sin θ

example : average 0 = 0 := by
  have h := MathlibExt.Physics.langevin_orientation_polarization
    (N := 2) (p₀ := 3) (k := 2) (T := 3) (ε₀ := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [average] using! (h.1 0 (by norm_num)).1

example :
    (∫ θ in (0 : ℝ)..π, cos θ * exp (cos θ) * sin θ) /
      (∫ θ in (0 : ℝ)..π, exp (cos θ) * sin θ) = cosh 1 / sinh 1 - 1 := by
  have h := MathlibExt.Physics.langevin_orientation_polarization
    (N := 2) (p₀ := 3) (k := 2) (T := 3) (ε₀ := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hn : (3 : ℝ) * 2 / (2 * 3) = 1 := by norm_num
  simpa [hn] using! (h.1 2 (by norm_num)).1

example : DifferentiableAt ℝ
    (fun x : ℝ => if x = 0 then 0 else cosh x / sinh x - 1 / x) 0 := by
  have h := MathlibExt.Physics.langevin_orientation_polarization
    (N := 2) (p₀ := 3) (k := 2) (T := 3) (ε₀ := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (analyticWithinAt_univ.mp (h.2.1.1 0 (mem_univ 0))).differentiableAt

example : cosh (-1) / sinh (-1) - 1 / (-1 : ℝ) = -(cosh 1 / sinh 1 - 1) := by
  have h := MathlibExt.Physics.langevin_orientation_polarization
    (N := 2) (p₀ := 3) (k := 2) (T := 3) (ε₀ := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using! h.2.1.2.1 1

example : 0 ≤ cosh 1 / sinh 1 - 1 ∧ cosh 1 / sinh 1 - 1 < 1 := by
  have h := MathlibExt.Physics.langevin_orientation_polarization
    (N := 2) (p₀ := 3) (k := 2) (T := 3) (ε₀ := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using! h.2.1.2.2.1 1 (by norm_num)

example : Tendsto (fun x : ℝ => if x = 0 then 0 else cosh x / sinh x - 1 / x)
    atTop (𝓝 1) := by
  have h := MathlibExt.Physics.langevin_orientation_polarization
    (N := 2) (p₀ := 3) (k := 2) (T := 3) (ε₀ := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h.2.1.2.2.2.1

example : (fun x : ℝ => (if x = 0 then 0 else cosh x / sinh x - 1 / x) - x / 3)
    =O[𝓝 0] (fun x : ℝ => x ^ 3) := by
  have h := MathlibExt.Physics.langevin_orientation_polarization
    (N := 2) (p₀ := 3) (k := 2) (T := 3) (ε₀ := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h.2.1.2.2.2.2

example : (fun E : ℝ => 6 * average E - E) =O[𝓝 0] (fun E : ℝ => E ^ 3) := by
  have h := MathlibExt.Physics.langevin_orientation_polarization
    (N := 2) (p₀ := 3) (k := 2) (T := 3) (ε₀ := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx (E : ℝ) : 3 * E / 6 = E / 2 := by ring
  have hA : (2 : ℝ) * 3 = 6 := by norm_num
  have hB : (2 : ℝ) * 3 ^ 2 / (3 * 2 * 3) = 1 := by norm_num
  simpa [average, hx, hA, hB] using! h.2.2.1

example : Tendsto (fun E : ℝ => 6 * average E / (5 * E)) (𝓝[>] 0) (𝓝 (1 / 5)) := by
  have h := MathlibExt.Physics.langevin_orientation_polarization
    (N := 2) (p₀ := 3) (k := 2) (T := 3) (ε₀ := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx (E : ℝ) : 3 * E / 6 = E / 2 := by ring
  have hA : (2 : ℝ) * 3 = 6 := by norm_num
  have hB : (2 : ℝ) * 3 ^ 2 / (3 * 5 * 2 * 3) = 1 / 5 := by norm_num
  simpa [average, hx, hA, hB] using! h.2.2.2

end MathlibExtTest.Physics.LangevinOrientationPolarization
