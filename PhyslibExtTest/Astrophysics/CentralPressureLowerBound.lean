/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Astrophysics.CentralPressureLowerBound
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the central pressure lower bound

The bound is applied to constant density and to increasing density that vanishes at the
centre, with unit radius and gravitational constant and polynomial equilibrium pressures.

Source: O. R. Pols, [*Stellar Structure and Evolution*][pols], lecture notes, Utrecht University
(2011), Section 2.2, Eqs. (2.15)–(2.16).

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf
-/

open MeasureTheory Set Real

namespace MathlibExtTest.Physics.CentralPressureLowerBound

private lemma constant_density_mass (r : ℝ) :
    (∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * (1 : ℝ)) = 4 * π * r ^ 3 / 3 := by
  simp only [mul_one, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

private lemma increasing_density_mass (r : ℝ) :
    (∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * s) = π * r ^ 4 := by
  have heq : (fun s : ℝ => 4 * π * s ^ 2 * s) = fun s => (4 * π) * s ^ 3 := by
    funext s
    ring
  rw [heq, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

example : (2 : ℝ) * π / 9 < 2 * π / 3 := by
  have hcont : ContDiffOn ℝ 1 (fun r : ℝ => 2 * π * (1 - r ^ 2) / 3) (Icc 0 1) :=
    (contDiffOn_const.mul (contDiffOn_const.sub (contDiffOn_id.pow 2))).div_const 3
  have hhydro : ∀ r ∈ Ioc (0 : ℝ) 1,
      derivWithin (fun r : ℝ => 2 * π * (1 - r ^ 2) / 3) (Icc 0 1) r =
        -(1 : ℝ) * (∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * (1 : ℝ)) * 1 / r ^ 2 := by
    intro r hr
    have hd : HasDerivAt (fun r : ℝ => 2 * π * (1 - r ^ 2) / 3)
        (-4 * π * r / 3) r := by
      convert (((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).fun_pow 2)).const_mul
        (2 * π)).div_const 3 using 1
      · rfl
      · dsimp
        ring
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one r ⟨hr.1.le, hr.2⟩),
      constant_density_mass]
    field_simp [hr.1.ne']
  have hmass : 0 < ∫ s in (0 : ℝ)..1, 4 * π * s ^ 2 * (1 : ℝ) := by
    rw [constant_density_mass]
    positivity
  have h := MathlibExt.Physics.central_pressure_lower_bound zero_lt_one zero_lt_one
    (fun _ => 1) (fun r => 2 * π * (1 - r ^ 2) / 3) continuousOn_const
    (fun _ _ => zero_le_one) hmass hcont (by norm_num) hhydro
  norm_num [constant_density_mass] at h
  convert h using 1
  field_simp
  ring

example : π / 8 < π / 4 := by
  have hcont : ContDiffOn ℝ 1 (fun r : ℝ => π * (1 - r ^ 4) / 4) (Icc 0 1) :=
    (contDiffOn_const.mul (contDiffOn_const.sub (contDiffOn_id.pow 4))).div_const 4
  have hhydro : ∀ r ∈ Ioc (0 : ℝ) 1,
      derivWithin (fun r : ℝ => π * (1 - r ^ 4) / 4) (Icc 0 1) r =
        -(1 : ℝ) * (∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * s) * r / r ^ 2 := by
    intro r hr
    have hd : HasDerivAt (fun r : ℝ => π * (1 - r ^ 4) / 4) (-π * r ^ 3) r := by
      convert (((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).fun_pow 4)).const_mul
        π).div_const 4 using 1
      · rfl
      · dsimp
        ring
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one r ⟨hr.1.le, hr.2⟩),
      increasing_density_mass]
    field_simp [hr.1.ne']
  have hmass : 0 < ∫ s in (0 : ℝ)..1, 4 * π * s ^ 2 * s := by
    rw [increasing_density_mass]
    positivity
  have h := MathlibExt.Physics.central_pressure_lower_bound zero_lt_one zero_lt_one
    id (fun r => π * (1 - r ^ 4) / 4) continuousOn_id (by intro r hr; exact hr.1)
    hmass hcont (by norm_num) hhydro
  norm_num [increasing_density_mass, id_def] at h
  convert h using 1
  field_simp [pi_pos.ne']

end MathlibExtTest.Physics.CentralPressureLowerBound
