/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.AlexandrovGeometry.ModelTrig

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital

/-!
# The quotient of the model cosine by the model sine

This file studies the quotient `cs_κ / sn_κ` of the model functions `AlexandrovGeometry.modelCos`
(`cs_κ`) and `AlexandrovGeometry.modelSin` (`sn_κ`), the model solution of the Riccati equation
`y' + y ^ 2 + κ = 0`.

## Main results

* `AlexandrovGeometry.modelSin_pos`: `sn_κ t > 0` for `0 < t`, and `t < π / √κ` if `κ > 0`;
  `AlexandrovGeometry.modelCos_pos_of_nonpos`: `cs_κ > 0` for `κ ≤ 0`.
* `AlexandrovGeometry.hasDerivAt_modelCos_div_modelSin`: where `sn_κ ≠ 0`, the quotient
  `y = cs_κ / sn_κ` solves `y' + y ^ 2 + κ = 0`; its explicit forms are
  `modelCos_div_modelSin_zero_left` (`1 / t`), `modelCos_div_modelSin_of_pos`
  (`√κ cot (√κ t)`) and `modelCos_div_modelSin_of_neg` (`√(-κ) cosh (√(-κ) t) / sinh (√(-κ) t)`).
* `AlexandrovGeometry.tendsto_modelCos_div_modelSin_sub_inv`: `cs_κ t / sn_κ t - 1 / t → 0` as
  `t → 0⁺`.

## References

* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Topology

namespace AlexandrovGeometry

/-- The model sine `sn_κ` is positive at `t > 0`, provided `t < π / √κ` when `κ > 0`. -/
theorem modelSin_pos {κ t : ℝ} (ht : 0 < t) (htκ : 0 < κ → t < Real.pi / √κ) :
    0 < modelSin κ t := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · have hs : 0 < √(-κ) := Real.sqrt_pos.mpr (neg_pos.mpr hκ)
    rw [modelSin_of_neg hκ]
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hs ht)) hs
  · rwa [modelSin_zero_left]
  · have hs : 0 < √κ := Real.sqrt_pos.mpr hκ
    rw [modelSin_of_pos hκ]
    refine div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hs ht) ?_) hs
    have := htκ hκ
    rwa [lt_div_iff₀ hs, mul_comm] at this

/-- For `κ ≤ 0`, the model cosine `cs_κ` is positive everywhere. -/
theorem modelCos_pos_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) (t : ℝ) : 0 < modelCos κ t := by
  rcases hκ.lt_or_eq with hκ | rfl
  · rw [modelCos_of_neg hκ]
    exact Real.cosh_pos _
  · rw [modelCos_zero_left]
    exact one_pos

/-- **The model Riccati solution.** Where `sn_κ t ≠ 0`, the quotient `y = cs_κ / sn_κ` has
derivative `-y ^ 2 - κ` at `t`, so it solves `y' + y ^ 2 + κ = 0`. -/
theorem hasDerivAt_modelCos_div_modelSin {κ t : ℝ} (ht : modelSin κ t ≠ 0) :
    HasDerivAt (fun s ↦ modelCos κ s / modelSin κ s)
      (-(modelCos κ t / modelSin κ t) ^ 2 - κ) t := by
  convert (hasDerivAt_modelCos κ t).div (hasDerivAt_modelSin κ t) ht using 1
  field_simp
  ring

/-- For `κ = 0` the model Riccati solution is `t ↦ 1 / t`. -/
theorem modelCos_div_modelSin_zero_left (t : ℝ) : modelCos 0 t / modelSin 0 t = t⁻¹ := by
  rw [modelCos_zero_left, modelSin_zero_left, one_div]

/-- For `κ > 0` the model Riccati solution is `t ↦ √κ cot (√κ t)`. -/
theorem modelCos_div_modelSin_of_pos {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    modelCos κ t / modelSin κ t = √κ * Real.cot (√κ * t) := by
  rw [modelCos_of_pos hκ, modelSin_of_pos hκ, div_div_eq_mul_div, Real.cot_eq_cos_div_sin]
  ring

/-- For `κ < 0` the model Riccati solution is `t ↦ √(-κ) cosh (√(-κ) t) / sinh (√(-κ) t)`. -/
theorem modelCos_div_modelSin_of_neg {κ : ℝ} (hκ : κ < 0) (t : ℝ) :
    modelCos κ t / modelSin κ t =
      √(-κ) * (Real.cosh (√(-κ) * t) / Real.sinh (√(-κ) * t)) := by
  rw [modelCos_of_neg hκ, modelSin_of_neg hκ, div_div_eq_mul_div]
  ring

/-- Near `0⁺`, the model Riccati solution behaves like `1 / t`:
`cs_κ t / sn_κ t - 1 / t → 0` as `t → 0⁺`. -/
theorem tendsto_modelCos_div_modelSin_sub_inv (κ : ℝ) :
    Tendsto (fun t ↦ modelCos κ t / modelSin κ t - t⁻¹) (𝓝[>] 0) (𝓝 0) := by
  -- `N t = t cs_κ t - sn_κ t` satisfies `N t / t ^ 2 → 0` by l'Hôpital's rule
  set N : ℝ → ℝ := fun t ↦ t * modelCos κ t - modelSin κ t
  have hN : ∀ t, HasDerivAt N (-κ * t * modelSin κ t) t := fun t ↦ by
    convert ((hasDerivAt_id' t).mul (hasDerivAt_modelCos κ t)).sub (hasDerivAt_modelSin κ t)
      using 1
    ring
  have hsn : Continuous (modelSin κ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_modelSin κ t).continuousAt
  have hcs : Continuous (modelCos κ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_modelCos κ t).continuousAt
  have hN0 : Tendsto N (𝓝[>] 0) (𝓝 0) := by
    have : Continuous N := (continuous_id.mul hcs).sub hsn
    simpa [N, modelSin_zero_right] using this.continuousWithinAt.tendsto (x := (0 : ℝ))
      (s := Ioi 0)
  have hsq0 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hratio : Tendsto (fun t ↦ -κ * t * modelSin κ t / (2 * t)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t ↦ -κ / 2 * modelSin κ t) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun t ↦ -κ / 2 * modelSin κ t := continuous_const.mul hsn
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [modelSin_zero_right, mul_zero] at this
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    field_simp
  have hNsq : Tendsto (fun t ↦ N t / t ^ 2) (𝓝[>] 0) (𝓝 0) :=
    HasDerivAt.lhopital_zero_right_on_Ioo zero_lt_one (fun t _ ↦ hN t)
      (fun t _ ↦ by simpa using hasDerivAt_pow 2 t) (fun t ht ↦ by
        have : 0 < t := ht.1
        positivity) hN0 hsq0 (by simpa [mul_comm] using hratio)
  -- `sn_κ t / t → 1`
  have hslope : Tendsto (fun t ↦ modelSin κ t / t) (𝓝[>] 0) (𝓝 1) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_modelSin κ 0)).mono_left
      (nhdsGT_le_nhdsNE (0 : ℝ))
    simpa [modelSin_zero_right, modelCos_zero_right, div_eq_inv_mul] using h
  have hlim := hNsq.div hslope one_ne_zero
  rw [zero_div] at hlim
  refine hlim.congr' ?_
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < modelSin κ t := by
    rcases le_or_gt κ 0 with hκ | hκ
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact modelSin_pos ht fun h ↦ absurd h (not_lt.mpr hκ)
    · filter_upwards [Ioo_mem_nhdsGT (div_pos Real.pi_pos (Real.sqrt_pos.mpr hκ))] with t ht
      exact modelSin_pos ht.1 fun _ ↦ ht.2
  filter_upwards [self_mem_nhdsWithin, hpos] with t (ht : 0 < t) hs
  simp only [Pi.div_apply, N]
  field_simp

end AlexandrovGeometry
