/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.BabuskaBrezziWellPosed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.InnerProductSpace.BabuskaBrezziWellPosed

open MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi
open MathlibExt.Analysis.InnerProductSpace.BanachNecasBabuska
open ContinuousLinearMap
open scoped RealInnerProductSpace

private noncomputable def coupling : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private theorem coupling_flip : coupling.flip = coupling := by
  apply ContinuousLinearMap.ext
  intro p
  apply ContinuousLinearMap.ext
  intro v
  change (InnerProductSpace.toDual ℝ ℝ v) p = (InnerProductSpace.toDual ℝ ℝ p) v
  simp only [InnerProductSpace.toDual_apply_apply]
  exact real_inner_comm _ _

private theorem kernel_zero (v : LinearMap.ker coupling.toLinearMap) : v = 0 := by
  apply Subtype.ext
  have h : coupling (v : ℝ) = 0 := v.property
  have hr : ‖(v : ℝ)‖ = 0 := calc
    ‖(v : ℝ)‖ = ‖coupling (v : ℝ)‖ := (LinearIsometryEquiv.norm_map _ _).symm
    _ = 0 := by rw [h, norm_zero]
  exact norm_eq_zero.mp hr

private theorem kernel_lower (v : LinearMap.ker coupling.toLinearMap) :
    1 * ‖v‖ ≤ ‖kernelForm 0 coupling v‖ := by
  rw [kernel_zero v]
  simp

private theorem kernel_nondegenerate : IsNondegenerate (kernelForm 0 coupling) :=
  fun v _ => kernel_zero v

private theorem multiplier_lower (p : ℝ) : 1 * ‖p‖ ≤ ‖coupling.flip p‖ := by
  rw [one_mul, coupling_flip]
  exact (LinearIsometryEquiv.norm_map _ _).ge

-- A full-rank constraint with nonzero data on both equations; the kernel is zero.
example : ∃! z : ℝ × ℝ,
    IsSolution 0 coupling (coupling 3) (coupling 2) z.1 z.2 := by
  exact ((wellPosed_iff_and_estimates 0 coupling).1.mpr
    ⟨⟨1, zero_lt_one, kernel_lower⟩, kernel_nondegenerate,
      ⟨1, zero_lt_one, multiplier_lower⟩⟩) (coupling 3) (coupling 2)

-- Both explicit estimates are supplied by the same public theorem for these nonzero loads.
example : ∃ u p, IsSolution 0 coupling (coupling 3) (coupling 2) u p ∧ ‖u‖ ≤ 5 ∧ ‖p‖ ≤ 3 := by
  have hc (x : ℝ) : ‖coupling x‖ = ‖x‖ := LinearIsometryEquiv.norm_map _ _
  have h := (wellPosed_iff_and_estimates 0 coupling).2 1 1 zero_lt_one zero_lt_one
    kernel_lower kernel_nondegenerate multiplier_lower (coupling 3) (coupling 2)
  have h₃ : ‖coupling 3‖ = 3 := by rw [hc]; norm_num
  have h₂ : ‖coupling 2‖ = 2 := by rw [hc]; norm_num
  norm_num [h₃, h₂] at h
  exact h

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def planeEnergy : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ Plane).toContinuousLinearEquiv.toContinuousLinearMap

private noncomputable def planeCoupling : Plane →L[ℝ] ℝ →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (ContinuousLinearMap.id ℝ ℝ)

private theorem plane_kernel_self (v : LinearMap.ker planeCoupling.toLinearMap) :
    kernelForm planeEnergy planeCoupling v v = ‖v‖ ^ 2 := by
  rw [kernelForm_apply]
  change (InnerProductSpace.toDual ℝ Plane (v : Plane)) (v : Plane) = ‖(v : Plane)‖ ^ 2
  rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]

private theorem plane_kernel_lower (v : LinearMap.ker planeCoupling.toLinearMap) :
    1 * ‖v‖ ≤ ‖kernelForm planeEnergy planeCoupling v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · have h := (kernelForm planeEnergy planeCoupling v).le_opNorm v
    rw [plane_kernel_self, Real.norm_of_nonneg (sq_nonneg _), pow_two] at h
    rw [one_mul]
    exact (mul_le_mul_right₀ (norm_pos_iff.mpr hv)).mp h

private theorem plane_kernel_nondegenerate : IsNondegenerate (kernelForm planeEnergy planeCoupling) := by
  intro v hv
  have h := hv v
  rw [plane_kernel_self] at h
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)

private theorem plane_multiplier_lower (p : ℝ) : 1 * ‖p‖ ≤ ‖planeCoupling.flip p‖ := by
  let e : Plane := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have her : e (0 : Fin 2) = 1 := by simp [e, PiLp.single_apply]
  have h := (planeCoupling.flip p).le_opNorm e
  change ‖e (0 : Fin 2) * p‖ ≤ ‖planeCoupling.flip p‖ * ‖e‖ at h
  simpa only [her, he, one_mul, mul_one] using h

-- The first coordinate is constrained and the second coordinate is a free kernel direction.
example : ∃! z : Plane × ℝ,
    IsSolution planeEnergy planeCoupling
      (3 • EuclideanSpace.proj (0 : Fin 2) + 5 • EuclideanSpace.proj (1 : Fin 2))
      (2 • ContinuousLinearMap.id ℝ ℝ) z.1 z.2 := by
  exact ((wellPosed_iff_and_estimates planeEnergy planeCoupling).1.mpr
    ⟨⟨1, zero_lt_one, plane_kernel_lower⟩, plane_kernel_nondegenerate,
      ⟨1, zero_lt_one, plane_multiplier_lower⟩⟩) _ _

end MathlibExtTest.Analysis.InnerProductSpace.BabuskaBrezziWellPosed
