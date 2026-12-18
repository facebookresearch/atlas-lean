/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.BabuskaBrezziWellPosed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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

-- This fixture is deliberately noncoercive, with α = 2 and β = 3.
private noncomputable def negativeEnergy : Plane →L[ℝ] Plane →L[ℝ] ℝ := (-2 : ℝ) • planeEnergy

private noncomputable def scaledCoupling : Plane →L[ℝ] ℝ →L[ℝ] ℝ := (3 : ℝ) • planeCoupling

private noncomputable def basisAxis (i : Fin 2) : Plane := EuclideanSpace.single i (1 : ℝ)

private theorem axis_norm (i : Fin 2) : ‖basisAxis i‖ = 1 := by simp [basisAxis]

private theorem axis_inner (i : Fin 2) (w : Plane) : ⟪basisAxis i, w⟫_ℝ = w i := by
  simp [basisAxis, EuclideanSpace.inner_single_left]

private theorem negativeEnergy_apply (u w : Plane) : negativeEnergy u w = -2 * ⟪u, w⟫_ℝ := by
  change (-2 : ℝ) * (InnerProductSpace.toDual ℝ Plane u) w = _
  rw [InnerProductSpace.toDual_apply_apply]

private theorem scaledCoupling_apply (u : Plane) (q : ℝ) : scaledCoupling u q = 3 * u 0 * q := by
  change (3 : ℝ) * (u 0 * q) = _
  ring

-- The second axis is a nonzero kernel direction with negative energy.
example : ∃ v : LinearMap.ker scaledCoupling.toLinearMap,
    v ≠ 0 ∧ negativeEnergy (v : Plane) (v : Plane) < 0 := by
  have hb : scaledCoupling (basisAxis 1) = 0 := by
    apply ContinuousLinearMap.ext
    intro p
    simp [scaledCoupling_apply, basisAxis, PiLp.single_apply]
  refine ⟨⟨basisAxis 1, hb⟩, ?_, ?_⟩
  · intro h
    have h' : basisAxis 1 = (0 : Plane) := congrArg Subtype.val h
    have hn := axis_norm 1
    rw [h', norm_zero] at hn
    norm_num at hn
  · rw [negativeEnergy_apply, real_inner_self_eq_norm_sq, axis_norm]
    norm_num

-- Solve all loads directly, without calling either the well-posedness theorem or uniqueness lemma.
private theorem independently_wellPosed (f : Plane →L[ℝ] ℝ) (g : ℝ →L[ℝ] ℝ) :
    ∃! z : Plane × ℝ, IsSolution negativeEnergy scaledCoupling f g z.1 z.2 := by
  let y := (InnerProductSpace.toDual ℝ Plane).symm f
  have hy : InnerProductSpace.toDual ℝ Plane y = f :=
    (InnerProductSpace.toDual ℝ Plane).apply_symm_apply f
  have hf (w : Plane) : ⟪y, w⟫_ℝ = f w := by
    rw [← InnerProductSpace.toDual_apply_apply, hy]
  have hg (q : ℝ) : g q = q * g 1 := by
    calc
      g q = g (q • (1 : ℝ)) := by simp
      _ = _ := by rw [map_smul] <;> rfl
  have he : basisAxis 0 (0 : Fin 2) = 1 := by simp [basisAxis, PiLp.single_apply]
  let d := g 1 / 3 + (1 / 2 : ℝ) * y 0
  let u : Plane := (-1 / 2 : ℝ) • y + d • basisAxis 0
  let p := 2 * d / 3
  have hu : u (0 : Fin 2) = g 1 / 3 := by
    change (-1 / 2 : ℝ) * y 0 + d * basisAxis 0 (0 : Fin 2) = g 1 / 3
    rw [he]
    dsimp [d]
    ring
  have hs : IsSolution negativeEnergy scaledCoupling f g u p := by
    constructor
    · intro w
      have hinner : ⟪u, w⟫_ℝ = (-1 / 2 : ℝ) * f w + d * w 0 := by
        simp only [u, inner_add_left, real_inner_smul_left, hf, axis_inner]
      rw [negativeEnergy_apply, scaledCoupling_apply, hinner]
      dsimp [p]
      ring
    · intro q
      rw [scaledCoupling_apply, hu, hg q]
      ring
  refine ⟨(u, p), hs, ?_⟩
  rintro ⟨v, q⟩ hv
  have hcoord : v (0 : Fin 2) = u (0 : Fin 2) := by
    have h₁ := hv.2 (1 : ℝ)
    have h₂ := hs.2 (1 : ℝ)
    simp only [scaledCoupling_apply, mul_one] at h₁ h₂
    linarith
  have hp : q = p := by
    have h₁ := hv.1 (basisAxis 0)
    have h₂ := hs.1 (basisAxis 0)
    rw [negativeEnergy_apply, scaledCoupling_apply, real_inner_comm v (basisAxis 0),
      axis_inner, he, hcoord] at h₁
    rw [negativeEnergy_apply, scaledCoupling_apply, real_inner_comm u (basisAxis 0),
      axis_inner, he] at h₂
    linarith
  have hinner (w : Plane) : ⟪v, w⟫_ℝ = ⟪u, w⟫_ℝ := by
    have h₁ := hv.1 w
    have h₂ := hs.1 w
    rw [negativeEnergy_apply, hp] at h₁
    rw [negativeEnergy_apply] at h₂
    linarith
  have hnorm : ‖v - u‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, hinner (v - u), sub_self]
  exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hnorm))) hp

private theorem negative_kernel_lower (v : LinearMap.ker scaledCoupling.toLinearMap) :
    2 * ‖v‖ ≤ ‖kernelForm negativeEnergy scaledCoupling v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · have h := (kernelForm negativeEnergy scaledCoupling v).le_opNorm v
    rw [kernelForm_apply, negativeEnergy_apply, real_inner_self_eq_norm_sq, norm_mul,
      Real.norm_of_nonneg (sq_nonneg _)] at h
    norm_num at h
    apply (mul_le_mul_right₀ (norm_pos_iff.mpr hv)).mp
    simpa only [pow_two, mul_assoc] using h

private theorem scaled_multiplier_lower (p : ℝ) : 3 * ‖p‖ ≤ ‖scaledCoupling.flip p‖ := by
  have he : basisAxis 0 (0 : Fin 2) = 1 := by simp [basisAxis, PiLp.single_apply]
  have h := (scaledCoupling.flip p).le_opNorm (basisAxis 0)
  simp only [flip_apply, scaledCoupling_apply, he, axis_norm, mul_one, norm_mul] at h
  norm_num at h
  exact h

private theorem negativeEnergy_norm : ‖negativeEnergy‖ = 2 := by
  have h (v : Plane) : ‖negativeEnergy v‖ = 2 * ‖v‖ := by
    change ‖(-2 : ℝ) • (InnerProductSpace.toDual ℝ Plane v)‖ = _
    rw [norm_smul, LinearIsometryEquiv.norm_map]
    norm_num
  refine le_antisymm ((ContinuousLinearMap.opNorm_le_iff (by norm_num)).mpr fun v => (h v).le) ?_
  have hb := negativeEnergy.le_opNorm (basisAxis 0)
  simpa only [h, axis_norm, mul_one] using hb

private noncomputable def nonzeroLoad : Plane →L[ℝ] ℝ := (5 : ℝ) • planeEnergy (basisAxis 1)
private noncomputable def nonzeroConstraint : ℝ →L[ℝ] ℝ := (6 : ℝ) • coupling 1

example : (IsInfSup (kernelForm negativeEnergy scaledCoupling) ∧
    IsNondegenerate (kernelForm negativeEnergy scaledCoupling) ∧ IsInfSup scaledCoupling.flip) ∧
    ∃ u p, IsSolution negativeEnergy scaledCoupling nonzeroLoad nonzeroConstraint u p ∧
      ‖u‖ ≤ 13 / 2 ∧ ‖p‖ ≤ 6 := by
  have hn := (wellPosed_iff_and_estimates negativeEnergy scaledCoupling).1.mp independently_wellPosed
  refine ⟨hn, ?_⟩
  have h := (wellPosed_iff_and_estimates negativeEnergy scaledCoupling).2 2 3 (by norm_num)
    (by norm_num) negative_kernel_lower hn.2.1 scaled_multiplier_lower nonzeroLoad nonzeroConstraint
  have hf : ‖nonzeroLoad‖ = 5 := by
    change ‖(5 : ℝ) • (InnerProductSpace.toDual ℝ Plane (basisAxis 1))‖ = 5
    rw [norm_smul, LinearIsometryEquiv.norm_map, axis_norm]
    norm_num
  have hg : ‖nonzeroConstraint‖ = 6 := by
    change ‖(6 : ℝ) • (InnerProductSpace.toDual ℝ ℝ 1)‖ = 6
    rw [norm_smul, LinearIsometryEquiv.norm_map]
    norm_num
  norm_num [negativeEnergy_norm, hf, hg] at h
  exact h

end MathlibExtTest.Analysis.InnerProductSpace.BabuskaBrezziWellPosed
