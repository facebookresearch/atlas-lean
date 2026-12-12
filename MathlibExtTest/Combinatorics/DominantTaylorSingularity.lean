/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.DominantTaylorSingularity

open Filter FormalMultilinearSeries
open scoped Topology

private noncomputable def geometric : FormalMultilinearSeries ℂ ℂ ℂ :=
  ofScalars ℂ (fun _ => (1 : ℂ))

private lemma geometric_radius : geometric.radius = 1 := by
  simpa [geometric] using
    (ofScalars_radius_eq_inv_of_tendsto ℂ (fun _ => (1 : ℂ)) (r := 1) one_ne_zero
      (by simp))

private lemma geometric_sum {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    geometric.sum z = (1 - z)⁻¹ := by
  have hn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  change ofScalarsSum (fun _ => (1 : ℂ)) z = _
  simpa only [ofScalars_sum_eq, one_smul] using tsum_geometric_of_norm_lt_one hn

-- The boundary point opposite the pole has a holomorphic continuation.
example : ¬ geometric.IsDominantSingularity (-1) := by
  intro h
  obtain ⟨_, _, h⟩ := h
  rw [geometric_radius, ENNReal.toReal_one] at h
  refine h ⟨1, fun z => (1 - z)⁻¹, zero_lt_one, ?_, ?_⟩
  · intro z hz
    apply (analyticAt_const.sub analyticAt_id).inv
    intro hh
    have he : z = 1 := (sub_eq_zero.mp hh).symm
    subst z
    have hd : dist (1 : ℂ) (-1) = 2 := by
      rw [dist_eq_norm]
      norm_num
    have hlt : dist (1 : ℂ) (-1) < 1 := hz
    rw [hd] at hlt
    exact (by norm_num : ¬ (2 : ℝ) < 1) hlt
  · intro z hz
    exact (geometric_sum hz.2).symm

-- At the pole, multiplication by `1 - z` would force a continuous function to tend to both 0 and 1.
example : geometric.IsDominantSingularity 1 := by
  refine ⟨by simp [geometric_radius], by simp [geometric_radius], ?_⟩
  rw [geometric_radius, ENNReal.toReal_one]
  rintro ⟨ε, g, hε, hg, heq⟩
  have hc : (1 : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball _ (zero_lt_one : (0 : ℝ) < 1).ne']
    simp [Metric.mem_closedBall, dist_zero_right]
  let : NeBot (𝓝[Metric.ball (0 : ℂ) 1] 1) := mem_closure_iff_nhdsWithin_neBot.mp hc
  have hg' := (hg 1 (Metric.mem_ball_self hε)).continuousAt
  have hp : ContinuousAt (fun z : ℂ => (1 - z) * g z) 1 :=
    (continuousAt_const.sub continuousAt_id).mul hg'
  have hzero : Tendsto (fun z : ℂ => (1 - z) * g z) (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 0) := by
    have ht : Tendsto (fun z : ℂ => (1 - z) * g z) (𝓝[Metric.ball (0 : ℂ) 1] 1)
        (𝓝 ((1 - (1 : ℂ)) * g 1)) := hp.continuousWithinAt
    simpa only [sub_self, zero_mul] using ht
  have hprod : (fun z : ℂ => (1 - z) * g z) =ᶠ[𝓝[Metric.ball (0 : ℂ) 1] 1] fun _ => 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (1 : ℂ) hε), self_mem_nhdsWithin]
      with z hzε hz
    have hne : (1 : ℂ) - z ≠ 0 := by
      intro hh
      have hh' : z = 1 := (sub_eq_zero.mp hh).symm
      subst z
      simp [Metric.mem_ball, dist_zero_right] at hz
    rw [heq ⟨hzε, hz⟩, geometric_sum hz, mul_inv_cancel₀ hne]
  exact zero_ne_one (tendsto_nhds_unique hzero (tendsto_const_nhds.congr' hprod.symm))

example (ζ : ℂ) :
    ¬ (constFormalMultilinearSeries ℂ ℂ (1 : ℂ)).IsDominantSingularity ζ := by
  simp [IsDominantSingularity]
