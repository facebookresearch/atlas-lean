/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Electromagnetism.ElectricDipolePotential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the potential and field of an electric dipole

For permittivity `1` and dipole moment `(1, 2, 2)`, these tests compute the axial
pointwise limit, inverse-norm directional derivative, and electric field, bound the
scaled far-field remainder for separation `2`, and exclude uniform convergence on
the punctured ball of radius `2`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 6-2, Eqs. (6.8), (6.13)–(6.15), and Section 6-4, Eq. (6.16).
-/

open Filter Topology Asymptotics Real

namespace MathlibExtTest.Physics.ElectricDipolePotential

private noncomputable def moment : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 2]

private lemma moment_ne_zero : moment ≠ 0 := by simp [moment]

private lemma moment_norm : ‖moment‖ = 3 := by
  rw [EuclideanSpace.norm_eq]
  norm_num [moment, Fin.sum_univ_succ]
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private noncomputable def pairPotential (d : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖moment‖ / d / (4 * π) *
    (1 / ‖r - (d / 2) • (‖moment‖⁻¹ • moment)‖ -
      1 / ‖r + (d / 2) • (‖moment‖⁻¹ • moment)‖)

private noncomputable def dipolePotential (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ moment r / (4 * π * ‖r‖ ^ 3)

private lemma axial_potential : dipolePotential moment = 1 / (12 * π) := by
  simp [dipolePotential, moment_norm]
  ring

example : Tendsto (fun d => pairPotential d moment) (𝓝[>] 0) (𝓝 (1 / (12 * π))) := by
  have h := (MathlibExt.Physics.electricDipole_potential_and_field
    (by norm_num : (0 : ℝ) < 1) moment moment_ne_zero).1 moment moment_ne_zero
  simp only [mul_one] at h
  change Tendsto (fun d => pairPotential d moment) (𝓝[>] 0) (𝓝 (dipolePotential moment)) at h
  simpa only [axial_potential] using h

example : inner ℝ moment
    (gradient (fun x : EuclideanSpace ℝ (Fin 3) => 1 / ‖x‖) moment) = -(1 / 3 : ℝ) := by
  have h := (MathlibExt.Physics.electricDipole_potential_and_field
    (by norm_num : (0 : ℝ) < 1) moment moment_ne_zero).2.1 moment moment_ne_zero
  simp only [mul_one] at h
  change dipolePotential moment = -(1 / (4 * π)) * inner ℝ moment
    (gradient (fun x : EuclideanSpace ℝ (Fin 3) => 1 / ‖x‖) moment) at h
  rw [axial_potential] at h
  field_simp at h
  nlinarith [Real.pi_pos]

example : -gradient dipolePotential moment = (1 / (54 * π)) • moment := by
  have h := (MathlibExt.Physics.electricDipole_potential_and_field
    (by norm_num : (0 : ℝ) < 1) moment moment_ne_zero).2.2.1 moment moment_ne_zero
  simp only [mul_one] at h
  change -gradient dipolePotential moment = _ at h
  rw [h]
  norm_num [moment_norm, inner_smul_right, smul_smul]
  have hm : (3 : ℝ) • moment - moment = (2 : ℝ) • moment := by
    calc (3 : ℝ) • moment - moment = (3 : ℝ) • moment - (1 : ℝ) • moment := by
           rw [one_smul]
      _ = (3 - 1 : ℝ) • moment := (sub_smul (3 : ℝ) 1 moment).symm
      _ = (2 : ℝ) • moment := by norm_num
  rw [hm, smul_smul]
  congr 1
  ring

example : ∃ K : ℝ, ∀ᶠ r : EuclideanSpace ℝ (Fin 3) in
    comap (fun r : EuclideanSpace ℝ (Fin 3) => ‖r‖) atTop,
    |pairPotential 2 r - dipolePotential r| * ‖r‖ ^ 4 ≤ K := by
  have h := (MathlibExt.Physics.electricDipole_potential_and_field
    (by norm_num : (0 : ℝ) < 1) moment moment_ne_zero).2.2.2.1 2 (by norm_num)
  simp only [mul_one] at h
  change (fun r => pairPotential 2 r - dipolePotential r) =O[
    comap (fun r : EuclideanSpace ℝ (Fin 3) => ‖r‖) atTop] (fun r => 1 / ‖r‖ ^ 4) at h
  obtain ⟨K, hK⟩ := h.bound
  refine ⟨K, ?_⟩
  have hfar : ∀ᶠ r : EuclideanSpace ℝ (Fin 3) in
      comap (fun r : EuclideanSpace ℝ (Fin 3) => ‖r‖) atTop, 1 ≤ ‖r‖ :=
    tendsto_comap.eventually (eventually_ge_atTop 1)
  filter_upwards [hK, hfar] with r hr hR
  have hpos : 0 < ‖r‖ ^ 4 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_one, abs_pow, abs_norm] at hr
  exact (le_div_iff₀ hpos).mp (by simpa only [mul_one_div] using hr)

example : ¬ TendstoUniformlyOn pairPotential dipolePotential (𝓝[>] 0)
    {r : EuclideanSpace ℝ (Fin 3) | 0 < ‖r‖ ∧ ‖r‖ < 2} := by
  have h := (MathlibExt.Physics.electricDipole_potential_and_field
    (by norm_num : (0 : ℝ) < 1) moment moment_ne_zero).2.2.2.2 2 (by norm_num)
  simp only [mul_one] at h
  change ¬ TendstoUniformlyOn pairPotential dipolePotential (𝓝[>] 0)
    {r : EuclideanSpace ℝ (Fin 3) | 0 < ‖r‖ ∧ ‖r‖ < 2} at h
  exact h

end MathlibExtTest.Physics.ElectricDipolePotential
