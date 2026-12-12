/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.LogPotentialShells
import MathlibExt.Analysis.Integration.ScalarLineIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.CircleIntegral

open Set Filter Real Complex InnerProductSpace LogPotentialShells
open scoped Topology

private noncomputable abbrev kernel := fun z : ℂ => Real.log ‖z‖

-- Parts (a,b,d): no choice of the value at the center even gives a continuous extension there.
example : (∀ z : ℂ, z ≠ 0 → HarmonicAt kernel z) ∧ Tendsto kernel (𝓝[≠] 0) atBot ∧
    ¬ ∃ u : ℂ → ℝ, ContinuousAt u 0 ∧ ∀ z ≠ 0, u z = kernel z := by
  have H : Tendsto kernel (𝓝[≠] 0) atBot := tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  refine ⟨fun z hz => analyticAt_id.harmonicAt_log_norm (f := id) hz, H, ?_⟩
  rintro ⟨u, hc, hu⟩
  apply not_tendsto_nhds_of_tendsto_atBot H (u 0)
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz using hu z hz

-- Part (c) with the scalar line integral against speed, rather than the oriented complex integral.
private noncomputable abbrev avg (r : ℝ) := ScalarLineIntegral.weighted kernel (circleMap 0 r)
  0 (2 * π) / (2 * π * r)

private theorem avg_eq {r : ℝ} (hr : 0 < r) : avg r = Real.log r := by
  have H := mean_eq ({()} : Finset Unit) (fun _ => 1) (fun _ => (0 : ℂ)) 0 hr
  have h : circleAverage kernel 0 r = Real.log r := by simpa [kernel, max_eq_left hr.le] using H
  rw [← h, circleAverage_def, avg, ScalarLineIntegral.weighted]
  simp_rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hr]
  rw [intervalIntegral.integral_mul_const, smul_eq_mul]; field_simp

example : (∀ r > 0, avg r = Real.log r) ∧ Tendsto avg (𝓝[>] 0) atBot := by
  refine ⟨fun _ h => avg_eq h, tendsto_log_nhdsGT_zero.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr using (avg_eq hr).symm

-- A single boundary pole at distance two contributes a jump of 1/2 to the radial derivative.
example : let M := fun r => circleAverage (fun z : ℂ => Real.log ‖z - 2‖) 0 r
    HasDerivWithinAt M 0 (Iic 2) 2 ∧ HasDerivWithinAt M (1 / 2) (Ici 2) 2 ∧
      ¬ DifferentiableAt ℝ M 2 := by
  dsimp only
  have h := radial_derivatives ({()} : Finset Unit) (fun _ => 1) (fun _ => (2 : ℂ)) 0
    (by norm_num : (0 : ℝ) < 2)
  have d := differentiable_iff ({()} : Finset Unit) (fun _ => 1) (fun _ => (2 : ℂ)) 0
    (by norm_num : (0 : ℝ) < 2)
  norm_num at h d
  exact ⟨h.1, h.2, d⟩

-- Opposite poles with opposite weights on the *same radius* cancel despite being distinct points.
example : let M := fun r => circleAverage (fun z : ℂ => Real.log ‖z - 1‖ - Real.log ‖z + 1‖) 0 r
    DifferentiableAt ℝ M 1 := by
  dsimp only
  let q : Fin 2 → ℝ := ![1, -1]
  let a : Fin 2 → ℂ := ![1, -1]
  have h := (differentiable_iff Finset.univ q a 0 zero_lt_one).mpr (by
    norm_num [q, a, Fin.sum_univ_two])
  simpa [q, a, Fin.sum_univ_two, sub_eq_add_neg] using h
