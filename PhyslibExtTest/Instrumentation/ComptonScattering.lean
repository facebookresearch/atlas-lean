/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Instrumentation.ComptonScattering

open Real Set InnerProductGeometry WantedExt.Physics
open scoped RealInnerProductSpace

namespace PhyslibExtTest.Instrumentation.ComptonScattering

private noncomputable abbrev direction (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.basisFun (Fin 3) ℝ i

/-- In unit parameters, right-angle scattering has half the incident photon energy. Both shifts
are one, and the recoil energy is one half, strictly larger than the forward recoil of zero. -/
example :
    let p := direction 0 - (1 / 2 : ℝ) • direction 1
    1 / (1 + (1 - cos (π / 2))) = (1 / 2 : ℝ) ∧
      (1 / (1 / 2) - 1 / 1 : ℝ) = 1 ∧ (1 * 1 / (1 / 2) - 1 * 1 / 1 : ℝ) = 1 ∧
      √(1 + ‖p‖ ^ 2) - 1 = (1 / 2 : ℝ) ∧
      1 - 1 / (1 + (1 - cos 0)) = 0 ∧
      1 - 1 / (1 + (1 - cos 0)) < 1 - 1 / (1 + (1 - cos (π / 2))) := by
  let p := direction 0 - (1 / 2 : ℝ) • direction 1
  have he (i : Fin 3) : ‖direction i‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one i
  have horth : ⟪direction 0, direction 1⟫ = 0 := by
    unfold direction
    rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply]
    simp
  have ha : angle (direction 0) (direction 1) = π / 2 := by
    rw [angle, horth, zero_div, arccos_zero]
  have hnorm : ‖p‖ ^ 2 = (5 / 4 : ℝ) := by
    dsimp only [p]
    rw [norm_sub_sq_real, real_inner_smul_right, horth, norm_smul, he 0, he 1, Real.norm_eq_abs]
    norm_num
  have hroot : √(1 + ‖p‖ ^ 2) = (3 / 2 : ℝ) := by
    rw [hnorm, show (1 + 5 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num,
      sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hρθ : π / 2 ∈ Icc 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  have hresult := compton_scattering_energy (m := 1) (c := 1) (h := 1) (E := 1) (E' := 1 / 2)
    one_pos one_pos one_pos one_pos (by norm_num) (direction 0) (direction 1) p
    (he 0) (he 1) hρθ ha (by norm_num [hroot]) (by
      simp only [div_one, one_smul, p]
      abel)
  rcases hresult with ⟨⟨hE, hrecip⟩, hshift, hkin, hzero, hmono⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [one_pow, mul_one, div_one, one_mul] using hE.symm
  · simpa only [cos_pi_div_two, sub_zero, one_pow, mul_one, div_one] using hrecip
  · simpa only [cos_pi_div_two, sub_zero, one_pow, mul_one, div_one] using hshift
  · change √(1 + ‖p‖ ^ 2) - 1 = (1 / 2 : ℝ)
    norm_num at hkin
    exact hkin
  · simpa only [one_pow, mul_one, div_one, one_mul] using hzero
  · have hzeroMem : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
    simpa only [one_pow, mul_one, div_one, one_mul] using
      hmono hzeroMem hρθ (by positivity : (0 : ℝ) < π / 2)

end PhyslibExtTest.Instrumentation.ComptonScattering
