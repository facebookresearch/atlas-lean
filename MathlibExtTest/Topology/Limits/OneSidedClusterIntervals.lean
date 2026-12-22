/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Limits.OneSidedClusterIntervals
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A bounded arbitrary function, a singleton, genuine oscillation, and a gap -/

open Real Set Filter Topology Bornology

namespace OneSidedClusterIntervalsTest

-- Lebl I v6.3, §3.1, Exercise 3.1.13, p. 121. No continuity is needed for this exercise.
example {S : Set ℝ} {c : ℝ} (hc : AccPt c (𝓟 S)) (f : ℝ → ℝ) (hb : IsBounded (f '' S)) :
    ∃ (u : ℕ → ℝ) (y : ℝ), (∀ n, u n ∈ S \ {c}) ∧ Tendsto u atTop (𝓝 c) ∧
      Tendsto (f ∘ u) atTop (𝓝 y) := by
  obtain ⟨v, hv, hvc⟩ := mem_closure_iff_seq_limit.mp
    (mem_closure_iff_clusterPt.mpr (accPt_principal_iff_clusterPt.mp hc))
  have hmem (n : ℕ) : (f ∘ v) n ∈ closure (f '' S) := subset_closure (mem_image_of_mem _ (hv n).1)
  obtain ⟨y, _, φ, hφ, him⟩ := hb.isCompact_closure.tendsto_subseq hmem
  exact ⟨v ∘ φ, y, fun n ↦ hv (φ n), hvc.comp hφ.tendsto_atTop, him⟩

-- A constant has exactly one cluster value, even at a point excluded from the domain.
example : {y | MapClusterPt y (𝓝[>] (0 : ℝ)) (fun _ : ℝ ↦ (7 : ℝ))} = {7} := by
  have ht : Tendsto (fun _ : ℝ ↦ (7 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 7) := tendsto_const_nhds
  have H := (right_cluster_interval_of_continuousOn (f := fun _ ↦ (7 : ℝ)) zero_lt_one
    continuousOn_const (show MapsTo _ _ (Icc (7 : ℝ) 7) from fun _ _ ↦ ⟨le_rfl, le_rfl⟩)).1
  simpa [ht.liminf_eq, ht.limsup_eq] using H

private noncomputable def wave (x : ℝ) := cos x⁻¹

private theorem phase_cluster (t : ℝ) : MapClusterPt (cos t) (𝓝[>] (0 : ℝ)) wave := by
  let z (n : ℕ) : ℝ := t + (n : ℝ) * (2 * π)
  have hz : Tendsto z atTop atTop := tendsto_const_nhds.add_atTop
    (Filter.Tendsto.atTop_mul_const (by positivity : 0 < 2 * π) tendsto_natCast_atTop_atTop)
  have hpos : ∀ᶠ n in atTop, 0 < (z n)⁻¹ := (hz.eventually_gt_atTop 0).mono fun _ h ↦ inv_pos.mpr h
  have hi : Tendsto (fun n ↦ (z n)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp hz, hpos⟩
  apply MapClusterPt.of_comp hi
  apply Filter.Tendsto.mapClusterPt
  apply tendsto_const_nhds.congr
  intro n
  simp [wave, z, cos_add_nat_mul_two_pi]

-- The nondegenerate case gives genuine equality hits, not merely a subsequence tending to y.
example {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) : ∃ᶠ x in 𝓝[>] (0 : ℝ), wave x = y := by
  have hcont : ContinuousOn wave (Ioo 0 1) := by
    apply continuous_cos.comp_continuousOn
    exact continuousOn_id.inv₀ fun x hx ↦ hx.1.ne'
  have hb : MapsTo wave (Ioo 0 1) (Icc (-1) 1) := fun x _ ↦ ⟨neg_one_le_cos _, cos_le_one _⟩
  have hl : MapClusterPt (-1 : ℝ) (𝓝[>] (0 : ℝ)) wave := by simpa using phase_cluster π
  have hu : MapClusterPt (1 : ℝ) (𝓝[>] (0 : ℝ)) wave := by simpa using phase_cluster 0
  have H := right_cluster_interval_of_continuousOn zero_lt_one hcont hb
  have memI {z : ℝ} (hz : MapClusterPt z (𝓝[>] (0 : ℝ)) wave) :
      z ∈ Icc (liminf wave (𝓝[>] 0)) (limsup wave (𝓝[>] 0)) := by rw [← H.1]; exact hz
  exact H.2 y ⟨(memI hl).1.trans_lt hy.1, hy.2.trans_le (memI hu).2⟩

-- Closure alone would not imply a hit at an endpoint: id tends to 0 from the right but avoids 0.
example : MapClusterPt (0 : ℝ) (𝓝[>] (0 : ℝ)) id ∧ ¬ ∃ᶠ x in 𝓝[>] (0 : ℝ), id x = 0 := by
  refine ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).mapClusterPt, ?_⟩
  intro h
  obtain ⟨x, hx, hp⟩ := (h.and_eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact (show 0 < x from hp).ne' hx

private noncomputable def jump (x : ℝ) : ℝ := if x < 0 then -1 else 1

-- The two interval components can be disjoint, with no intermediate value at the puncture.
private theorem jump_clusters : {y | MapClusterPt y (𝓝[≠] (0 : ℝ)) jump} = {(1 : ℝ), -1} := by
  have hl : Tendsto jump (𝓝[<] (0 : ℝ)) (𝓝 (-1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s := Iio (0 : ℝ))] with x hx
    simp [jump, show x < 0 from hx]
  have hr : Tendsto jump (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
    simp [jump, (show 0 < x from hx).not_gt]
  have hcont : ContinuousOn jump (Ioo (-1) 1 \ {0}) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne (show x ≠ 0 from hx.2) with h | h
    · apply (continuousAt_const (y := -1)).congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds h] with t ht; simp [jump, ht]
    · apply (continuousAt_const (y := 1)).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds h] with t ht; simp [jump, ht.not_gt]
  have hb : MapsTo jump (Ioo (-1) 1 \ {0}) (Icc (-1) 1) := by
    intro x _; unfold jump; split_ifs <;> norm_num
  have H := punctured_cluster_intervals_of_continuousOn (by norm_num) zero_lt_one hcont hb
  simpa [hl.liminf_eq, hl.limsup_eq, hr.liminf_eq, hr.limsup_eq] using H

-- With a genuine jump, even shrinking the punctured neighborhoods cannot produce a basis
-- of order-connected images: both signs are cluster values but zero is never attained.
example : ¬ ∀ U ∈ 𝓝[≠] (0 : ℝ), ∃ V ∈ 𝓝[≠] (0 : ℝ), V ⊆ U ∧ (jump '' V).OrdConnected := by
  intro hV
  have hc (y : ℝ) (hy : y ∈ ({1, -1} : Set ℝ)) : MapClusterPt y (𝓝[≠] (0 : ℝ)) jump := by
    change y ∈ {z | MapClusterPt z (𝓝[≠] (0 : ℝ)) jump}
    rwa [jump_clusters]
  have h := frequently_eq_between_cluster_values hV (hc (-1) (by simp)) (hc 1 (by simp))
    (by norm_num : (-1 : ℝ) < 0) zero_lt_one
  obtain ⟨x, hx⟩ := h.exists
  unfold jump at hx
  split_ifs at hx <;> norm_num at hx

end OneSidedClusterIntervalsTest
