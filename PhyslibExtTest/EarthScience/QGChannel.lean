/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.QGChannel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Checks of the quasigeostrophic channel model -/

namespace EarthScience.QGChannel.Tests

open Set

private def shear : Field := fun _ _ y ↦ y * (1 - y)

private lemma dy_shear (t x y : ℝ) : dy shear t x y = 1 - 2 * y := by
  have h := (hasDerivAt_id y).mul ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y))
  change HasDerivAt (fun z : ℝ ↦ z * (1 - z)) _ y at h
  change deriv (fun z : ℝ ↦ z * (1 - z)) y = _
  rw [h.deriv]
  simp [id]
  ring

private lemma pv_shear (t x y : ℝ) :
    potentialVorticity 2 3 shear t x y = -2 - y * (1 - y) / 4 + 3 * y := by
  have hyy : dy (dy shear) t x y = -2 := by
    change deriv (dy shear t x) y = -2
    rw [show dy shear t x = (fun z ↦ 1 - 2 * z) by funext z; exact dy_shear t x z]
    simp
  unfold potentialVorticity
  rw [hyy]
  simp [dx, shear]
  ring

-- This nonzero stationary shear fits both walls; the equation uses its actual vorticity.
example (t x y : ℝ) : transportResidual shear (potentialVorticity 2 3 shear) t x y = 0 := by
  have hq : potentialVorticity 2 3 shear = fun _ _ z ↦ -2 - z * (1 - z) / 4 + 3 * z := by
    funext s u z; exact pv_shear s u z
  simp [hq, transportResidual, dt, dx, shear]

private lemma shear_smooth : SmoothNear univ 2 1 shear := by
  refine ⟨univ, isOpen_univ, subset_univ _, ?_⟩
  unfold joint shear
  fun_prop

private lemma shear_walls : ZeroWalls univ 2 1 shear := by
  intro t _ x _
  simp [shear]

private lemma shear_seam : PeriodicSeam univ 2 1 shear := by
  intro t _ y _ j _
  let a : ℝ × ℝ × ℝ := (0, 2, 0)
  have h : (fun z ↦ joint shear (a + z)) = joint shear := by funext z; simp [a, joint, shear]
  have hj := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := joint shear) j a (t, 0, y)
  rw [h] at hj
  simpa [a] using hj

-- At the northeast corner the normal derivative is nonzero, but both ambient tangential
-- derivatives exist and equal zero. Merely testing the value of `deriv` would miss existence.
example : dy shear 0 2 1 = -1 ∧ HasDerivAt (fun s ↦ shear s 2 1) 0 0 ∧
    HasDerivAt (fun z ↦ shear 0 z 1) 0 2 := by
  refine ⟨by norm_num [dy_shear], ?_⟩
  exact wall_derivatives isOpen_univ (by norm_num) (by norm_num) shear_smooth shear_walls
    (mem_univ _) (by norm_num) (Or.inr rfl)

-- This field vanishes throughout the channel, but its ambient zonal slice has a corner at x = 0.
private def kink : Field := fun _ x _ ↦ min x 0

private lemma kink_not_differentiable : ¬ DifferentiableAt ℝ (fun z ↦ kink 0 z 0) 0 := by
  have left : HasDerivWithinAt (fun z ↦ kink 0 z 0) 1 (Iic 0) 0 :=
    (hasDerivWithinAt_id _ _).congr_of_mem (fun _ hz ↦ min_eq_left hz) self_mem_Iic
  have right : HasDerivWithinAt (fun z ↦ kink 0 z 0) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Ici 0) (0 : ℝ)).congr_of_mem
      (fun _ hz ↦ min_eq_right hz) self_mem_Ici
  intro h
  have hl := (uniqueDiffOn_Iic _ _ self_mem_Iic).eq_deriv _ h.hasDerivAt.hasDerivWithinAt left
  have hr := (uniqueDiffOn_Ici _ _ self_mem_Ici).eq_deriv _ h.hasDerivAt.hasDerivWithinAt right
  exact one_ne_zero (hl.symm.trans hr)

private lemma kink_walls : ZeroWalls univ 2 1 kink := by
  intro t _ x hx
  exact ⟨min_eq_right hx.1, min_eq_right hx.1⟩

example : dx kink 0 0 0 = 0 ∧ ¬ SmoothNear univ 2 1 kink := by
  refine ⟨deriv_zero_of_not_differentiableAt kink_not_differentiable, ?_⟩
  intro smooth
  have h := wall_derivatives isOpen_univ (by norm_num) (by norm_num) smooth kink_walls
    (mem_univ (0 : ℝ)) (left_mem_Icc.mpr (by norm_num)) (Or.inl rfl)
  exact kink_not_differentiable h.2.differentiableAt

example : (∫ y in (0 : ℝ)..1, -dy shear 0 2 y) = 0 :=
  zonal_transport_eq_zero (by norm_num) shear_smooth shear_walls (mem_univ _) (by norm_num)

-- A nonstationary tracer checks the time coordinate and the orientation of both velocity terms.
example : transportResidual (fun _ x y ↦ 2 * x + y) (fun t x y ↦ t + 3 * x + 5 * y)
    0 0 0 = 8 := by
  norm_num [transportResidual, dt, dx, dy, deriv_add_const, deriv_const_add]

-- On the 2-by-1 channel, with deformation radius two, the shear has positive energy.
example (t : ℝ) : energy 2 1 2 shear t = 41 / 120 := by
  let F (y : ℝ) := y - 2 * y ^ 2 + (17 / 12) * y ^ 3 - y ^ 4 / 8 + y ^ 5 / 20
  let f (y : ℝ) := (1 - 2 * y) ^ 2 + (y * (1 - y)) ^ 2 / 4
  have hF (y : ℝ) : HasDerivAt F (f y) y := by
    have hy := hasDerivAt_id y
    have h₂ := hy.sub ((hy.pow 2).const_mul 2)
    have h₃ := h₂.add ((hy.pow 3).const_mul (17 / 12))
    have h₄ := h₃.sub ((hy.pow 4).div_const 8)
    have h := h₄.add ((hy.pow 5).div_const 20)
    change HasDerivAt F _ y at h
    exact h.congr_deriv (by simp [f, id]; ring)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have area := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y (_ : y ∈ uIcc 0 1) ↦ hF y) (hf.intervalIntegrable 0 1)
  have one : (∫ y in (0 : ℝ)..1, f y) = 41 / 120 := by rw [area]; norm_num [F]
  have line (x : ℝ) : (∫ y in (0 : ℝ)..1, (dx shear t x y) ^ 2 + (dy shear t x y) ^ 2 +
      (shear t x y) ^ 2 / 2 ^ 2) = 41 / 120 := by
    simpa [f, dx, shear, dy_shear, show (2 : ℝ) ^ 2 = 4 by norm_num] using one
  unfold energy
  simp_rw [line]
  norm_num

-- At rest q = βy, so potential enstrophy need not vanish. Unequal channel lengths test area.
example (t : ℝ) : enstrophy 2 3 1 2 (fun _ _ _ ↦ 0) t = 36 := by
  let rest : Field := fun _ _ _ ↦ 0
  have hdy : dy rest = rest := by funext s x y; simp [rest, dy]
  have hdx : dx rest = rest := by funext s x y; simp [rest, dx]
  have hq (x y : ℝ) : potentialVorticity 1 2 rest t x y = 2 * y := by
    simp only [potentialVorticity, hdx, hdy, rest]; ring
  have hi : (∫ y in (0 : ℝ)..3, (2 * y) ^ 2) = 36 := by
    simp_rw [mul_pow]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  change (∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..3, (potentialVorticity 1 2 rest t x y) ^ 2) / 2 = 36
  simp_rw [hq, hi]
  norm_num

-- Equal values at the periodic ends are not enough: the zonal slopes of this cap are opposite.
private def cap : Field := fun _ x _ ↦ x * (2 - x)

example : (∀ t y : ℝ, cap t 0 y = cap t 2 y) ∧ ¬ PeriodicSeam univ 2 1 cap := by
  refine ⟨by intro t y; simp [cap], ?_⟩
  intro h
  have hj := h 0 (mem_univ _) 0 (by norm_num) 1 (by decide)
  let v : ℝ × ℝ × ℝ := (0, 1, 0)
  have hdir := congrArg (fun A ↦ A (fun _ ↦ v)) hj
  simp only [iteratedFDeriv_one_apply] at hdir
  let X : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have de (p : ℝ × ℝ × ℝ) : fderiv ℝ (joint cap) p =
      X p • (0 - X) + (2 - X p) • X := by
    exact (X.hasFDerivAt.mul ((hasFDerivAt_const (c := (2 : ℝ)) p).sub X.hasFDerivAt)).fderiv
  simp only [de] at hdir
  norm_num [X, v] at hdir

end EarthScience.QGChannel.Tests
