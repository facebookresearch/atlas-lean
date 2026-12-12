/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Analytic.LeadingPowerFactor
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic

/-! # Leading coefficients of a geometric tail -/

open Set Filter Topology FormalMultilinearSeries

namespace LeadingPowerFactorTest

-- Removing the only nonzero coefficient from a real constant series leaves infinite radius.
example : (fslope^[1] (constFormalMultilinearSeries ℝ ℝ (4 : ℝ))).radius = ⊤ := by
  rw [radius_iterate_fslope, constFormalMultilinearSeries_radius]

-- The complex series z + z² + z³ + … has a single initial zero coefficient.
private def c (n : ℕ) : ℂ := if n = 0 then 0 else 1
private noncomputable abbrev p := ofScalars ℂ c

private lemma radius_one : p.radius = 1 := by
  have ht : Tendsto (fun n ↦ ‖c n‖ / ‖c n.succ‖) atTop (𝓝 (1 : ℝ)) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [c, hn.ne']
  simpa only [ENNReal.coe_one] using ofScalars_radius_eq_of_tendsto ℂ c (r := 1) one_ne_zero ht

private lemma hseries : HasFPowerSeriesOnBall p.sum p 0 p.radius :=
  p.hasFPowerSeriesOnBall (radius_one ▸ zero_lt_one)

private lemma origin_zero : p.sum 0 = 0 := by
  have h : p.coeff 0 = p.sum 0 := hseries.hasFPowerSeriesAt.coeff_zero 1
  simpa [p, c] using h.symm

private lemma somewhere_nonzero : ∃ z ∈ Metric.eball 0 p.radius, p.sum z ≠ 0 := by
  by_contra! h
  have localZero : ∀ᶠ z in 𝓝 (0 : ℂ), p.sum z = 0 :=
    Filter.mem_of_superset (Metric.eball_mem_nhds _ hseries.r_pos) h
  have hp := hseries.hasFPowerSeriesAt.locally_zero_iff.mp localZero
  have hcoeff : p.coeff 1 = 0 := coeff_eq_zero.mpr (by rw [hp]; rfl)
  simp [p, c] at hcoeff

-- The power actually removed is one, and the shifted factor takes value one at the center.
example : p.order = 1 ∧ ∃ g : ℂ → ℂ,
    HasFPowerSeriesOnBall g (fslope^[1] p) 0 1 ∧ g 0 = 1 := by
  obtain ⟨hpos, g, hg, _, _, _⟩ := exists_factor_onBall_at_order hseries origin_zero somewhere_nonzero
  have hc : p.coeff 1 ≠ 0 := by simp [p, c]
  have hle : p.order ≤ 1 := by
    by_contra! hlt
    exact hc (coeff_eq_zero.mpr (p.apply_eq_zero_of_lt_order hlt))
  have he : p.order = 1 := by omega
  have hv : (fslope^[p.order] p).coeff 0 = g 0 := hg.hasFPowerSeriesAt.coeff_zero 1
  refine ⟨he, g, ?_, ?_⟩
  · simpa only [he, radius_one] using hg
  · simpa [coeff_iterate_fslope, he, p, c] using hv.symm

-- The unit-disc result yields a factorization also at a genuinely nonreal point.
example : ∃ (k : ℕ) (g : ℂ → ℂ), 0 < k ∧ g 0 ≠ 0 ∧
    p.sum (Complex.I / 2) = (Complex.I / 2) ^ k * g (Complex.I / 2) := by
  have hin : Complex.I / 2 ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    norm_num [Metric.mem_ball, dist_zero_right, norm_div]
  obtain ⟨k, hk, _, g, _, _, hg, heq⟩ := exists_factor_on_unit_ball radius_one
    (by simpa only [radius_one] using hseries) origin_zero
    (by simpa only [radius_one] using somewhere_nonzero)
  exact ⟨k, g, hk, hg, heq _ hin⟩

end LeadingPowerFactorTest
