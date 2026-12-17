/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convolution.IntegrableKernelBoundedSignal
import Mathlib.Tactic.NormNum

/-!
# Causal box-kernel convolution tests

The box kernel and unit step probe the orientation of reflection, the almost-everywhere
causality condition at the step, and attainment of the gain bound.
-/

open MeasureTheory Filter Set
open MathlibExt.Analysis.IntegrableKernelBoundedSignalConvolutionWanted

private noncomputable def box : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator (fun _ => 1)

private noncomputable def step : ℝ → ℝ := (Ici (0 : ℝ)).indicator (fun _ => 1)

private theorem integrable_box : Integrable box volume := by
  refine (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const ?_)
  simp [Real.volume_Ioc]

private theorem step_measurable : AEStronglyMeasurable step volume :=
  aestronglyMeasurable_const.indicator measurableSet_Ici

private theorem step_bounded : ∀ᵐ t ∂volume, ‖step t‖ ≤ 1 := by
  exact .of_forall fun t => by
    by_cases ht : 0 ≤ t <;> simp [step, ht]

private theorem box_causal : ∀ᵐ τ ∂(volume.restrict (Iio (0 : ℝ))), box τ = 0 := by
  rw [ae_restrict_iff' measurableSet_Iio]
  exact .of_forall fun τ hτ => by
    have hn : τ ∉ Ioc (0 : ℝ) 1 := fun hmem => hmem.1.not_gt hτ
    simp [box, hn]

private theorem box_mass : (∫ τ, box τ ∂volume) = 1 := by
  unfold box
  rw [integral_indicator_const (1 : ℝ) measurableSet_Ioc]
  norm_num [Measure.real, Real.volume_Ioc]

-- The step does not agree with zero at 0, but it does agree almost everywhere on Iic 0.
example : (∫ τ, box τ • step (0 - τ) ∂volume) = 0 := by
  have hpast : ∀ᵐ σ ∂(volume.restrict (Iic (0 : ℝ))), step σ = (0 : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Iic]
    filter_upwards [volume.ae_ne (0 : ℝ)] with σ hσ hle
    have hneg : σ < 0 := lt_of_le_of_ne hle hσ
    simp [step, hneg.not_ge]
  have h := integrable_kernel_bounded_signal_convolution box step 1
    integrable_box step_measurable step_bounded
  simpa using h.2.2.2.2.2.2 box_causal 0 (fun _ => 0) hpast

private theorem box_step_at_one : (∫ τ, box τ • step (1 - τ) ∂volume) = 1 := by
  calc
    _ = ∫ τ, box τ ∂volume := by
      apply integral_congr_ae
      exact .of_forall fun τ => by
        by_cases hτ : τ ∈ Ioc (0 : ℝ) 1
        · simp [box, step, hτ, sub_nonneg.mpr hτ.2]
        · simp [box, hτ]
    _ = 1 := box_mass

example : ‖∫ τ, box τ • step (1 - τ) ∂volume‖ = (∫ τ, ‖box τ‖ ∂volume) * 1 := by
  have hnorm (τ : ℝ) : ‖box τ‖ = box τ := by
    by_cases hτ : τ ∈ Ioc (0 : ℝ) 1 <;> simp [box, hτ]
  simp only [hnorm, box_mass, box_step_at_one, norm_one, mul_one]

-- Changing the value at the boundary hit by reflection leaves the output at 1 unchanged.
example : (∫ τ, box τ • (if 1 - τ = 0 then 7 else step (1 - τ)) ∂volume) = 1 := by
  let step' (t : ℝ) : ℝ := if t = 0 then 7 else step t
  have heq : step =ᵐ[volume] step' := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
    simp [step', ht]
  have h := integrable_kernel_bounded_signal_convolution box step 1
    integrable_box step_measurable step_bounded
  exact (h.2.2.2.1 box step' (EventuallyEq.refl _ _) heq 1).symm.trans box_step_at_one
