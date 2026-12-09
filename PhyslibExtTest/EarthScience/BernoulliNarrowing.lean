/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.BernoulliNarrowing
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Pressure difference across a narrowing checks

Non-vacuity checks for `PhyslibExt.EarthScience.BernoulliNarrowing`: numbers satisfying continuity
and the equality of the heads, and a narrowing along a streamline of the stagnation-point flow.

## i. Overview

With `ρ = 2`, areas `2` and `1`, speeds `1` and `2` and pressures `4` and `1`, continuity and the
equality of the heads hold, and `EarthScience.pressure_sub_eq_of_head_eq` gives the pressure
difference `3`.

The flow is `y ↦ (y₀, -y₁, 0)`, with unit density, pressure `10 - ‖u y‖² / 2` and zero potential.
Its streamline `γ t = eᵗ e₀ + e⁻ᵗ e₁` meets the hypotheses of
`EarthScience.pressure_sub_eq_of_streamline` between `t = 0` and `t = 1`, where the speed grows
from `√2` to `√(e² + e⁻²)`.

## ii. Key results

No new definitions or results are introduced here.

## iii. Table of contents

- A. Continuity and equal heads
- B. The stagnation-point flow and its streamline
- C. The narrowing
-/

@[expose] public section

open EarthScience

namespace PhyslibExtTest.EarthScience.BernoulliNarrowing

/-! ## A. Continuity and equal heads -/

/-- With `ρ = 2`, areas `2` and `1`, speeds `1` and `2` and pressures `4` and `1`, continuity and
the equality of the heads hold, and the pressure difference is `3`. -/
example : (4 : ℝ) - 1 = 2 * 1 ^ 2 / 2 * (2 ^ 2 / 1 ^ 2 - 1) :=
  (pressure_sub_eq_of_head_eq (ρ := 2) (p₁ := 4) (p₂ := 1) (v₁ := 1) (v₂ := 2) (A₁ := 2) (A₂ := 1)
    two_pos one_pos (by norm_num) (by norm_num)).1

/-! ## B. The stagnation-point flow and its streamline -/

local notation "e₀" => EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

/-- The stagnation-point flow `y ↦ (y₀, -y₁, 0)`, as a continuous linear map. -/
private noncomputable def stagnation : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight e₀ - (EuclideanSpace.proj (1 : Fin 3)).smulRight e₁

/-- The streamline `t ↦ eᵗ e₀ + e⁻ᵗ e₁` of `stagnation`. -/
private noncomputable def curve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.exp t • e₀ + Real.exp (-t) • e₁

private lemma stagnation_curve (t : ℝ) :
    stagnation (curve t) = Real.exp t • e₀ - Real.exp (-t) • e₁ := by
  simp [stagnation, curve]

private lemma norm_sq_stagnation_curve (t : ℝ) :
    ‖stagnation (curve t)‖ ^ 2 = Real.exp t ^ 2 + Real.exp (-t) ^ 2 := by
  rw [stagnation_curve, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

private lemma pressure_differentiableAt (y : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (fun z => 10 - ‖stagnation z‖ ^ 2 / 2) y := by
  simp_rw [div_eq_mul_inv]
  exact (differentiableAt_const _).sub ((stagnation.differentiableAt.norm_sq ℝ).mul_const _)

private lemma euler (y : EuclideanSpace ℝ (Fin 3)) :
    @inner ℝ _ _ (stagnation y) ((fderiv ℝ stagnation y) (stagnation y)) +
      (1 / 1) * (fderiv ℝ (fun z => 10 - ‖stagnation z‖ ^ 2 / 2) y) (stagnation y) +
      (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ)) y) (stagnation y) = 0 := by
  have hq : HasFDerivAt (fun z => ‖stagnation z‖ ^ 2)
      (2 • (innerSL ℝ (stagnation y)).comp stagnation) y := stagnation.hasFDerivAt.norm_sq
  have hp := (hq.mul_const (2⁻¹ : ℝ)).const_sub (10 : ℝ)
  have hfun : (fun z => 10 - ‖stagnation z‖ ^ 2 / 2) =
      fun z => 10 - ‖stagnation z‖ ^ 2 * 2⁻¹ := by
    funext z
    ring
  rw [ContinuousLinearMap.fderiv, hfun, hp.fderiv, fderiv_fun_const]
  simp [ContinuousLinearMap.comp_apply, innerSL_apply_apply]

/-! ## C. The narrowing -/

/-- With `A₁ = ‖u (γ 1)‖ > A₂ = ‖u (γ 0)‖`, the second part of `pressure_sub_eq_of_streamline`
applies to this flow and gives `p (γ 1) < p (γ 0)`. -/
example : (fun z => 10 - ‖stagnation z‖ ^ 2 / 2) (curve 1) <
    (fun z => 10 - ‖stagnation z‖ ^ 2 / 2) (curve 0) := by
  have hγ : IsIntegralCurveOn curve (fun _ => (stagnation : _ → _)) Set.univ := by
    intro t _
    have h : HasDerivAt curve (Real.exp t • e₀ + (Real.exp (-t) * -1) • e₁) t :=
      ((Real.hasDerivAt_exp t).smul_const e₀).add
        (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).smul_const e₁)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    change _ = stagnation (curve t)
    rw [stagnation_curve, mul_neg_one, neg_smul, sub_eq_add_neg]
  have h0 : ‖stagnation (curve 0)‖ ^ 2 = 2 := by
    rw [norm_sq_stagnation_curve]
    norm_num
  have h1 : 2 < ‖stagnation (curve 1)‖ ^ 2 := by
    rw [norm_sq_stagnation_curve]
    have : (3 : ℝ) ≤ Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.add_one_le_exp (2 : ℝ)]
    nlinarith [sq_nonneg (Real.exp (-1))]
  have hpos : 0 < ‖stagnation (curve 0)‖ := by
    have := norm_nonneg (stagnation (curve 0))
    nlinarith
  have hlt : ‖stagnation (curve 0)‖ < ‖stagnation (curve 1)‖ :=
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  exact ((pressure_sub_eq_of_streamline stagnation (fun z => 10 - ‖stagnation z‖ ^ 2 / 2)
    (fun _ => 0) 1 one_pos curve isOpen_univ isPreconnected_univ hγ
    (fun t _ => stagnation.differentiableAt)
    (fun t _ => pressure_differentiableAt (curve t))
    (fun t _ => differentiableAt_const _) (fun t _ => euler (curve t)) (Set.mem_univ 0)
    (Set.mem_univ 1) rfl (abs_norm _).symm (abs_norm _).symm hpos
    (mul_comm _ _)).2 hlt hpos.ne').1

end PhyslibExtTest.EarthScience.BernoulliNarrowing
