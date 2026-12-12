/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.EverywhereSpikes

open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal

-- At grid level one, height two is attained even at the right endpoint, for cost at most one half.
example : ∃ h : I → ℝ, Integrable h ∧ h 1 = 2 ∧ (∫ x, h x) ≤ 1 / 2 := by
  obtain ⟨g, hg, hcover⟩ := exists_finite_spikes_cover_unitInterval 1
  obtain ⟨j, hj⟩ := hcover 1
  refine ⟨g j, (hg j).2.1, ?_, ?_⟩
  · convert hj using 1
    norm_num
  · convert (hg j).2.2.2 using 1
    norm_num

-- Removing finitely many indices cannot bound the sequence even at a single endpoint.
example : ∃ f : ℕ → I → ℝ, Tendsto (fun n ↦ ∫ x, f n x) atTop (𝓝 0) ∧
    ∃ k ≥ 1000, (100 : ℝ) < f k 0 := by
  obtain ⟨f, _, _, _, hInt, hTail⟩ := exists_small_integrals_unbounded_tails_unitInterval
  exact ⟨f, hInt, hTail 1000 0 100⟩

-- For a point mass, a full-measure convergence set must contain the atom itself.
example (f : ℕ → Bool → ℝ)
    (hs : (∑' n, ∫⁻ x, ‖f n x‖ₑ ∂Measure.dirac true) ≠ ⊤) :
    Tendsto (fun n ↦ f n true) atTop (𝓝 0) := by
  obtain ⟨E, hm, hμ, h⟩ := exists_conull_tendsto_zero_of_summable_integrals f
    (fun _ ↦ Measurable.of_discrete.aemeasurable) hs
  apply h true
  by_contra hn
  simp [Measure.dirac_apply' _ hm.compl, hn] at hμ

-- For counting measure, the exercise's full-measure set cannot omit either Boolean point.
example (f : ℕ → Bool → ℝ) (hs : (∑' n, ∫⁻ b, ‖f n b‖ₑ ∂Measure.count) ≠ ⊤) :
    ∀ b, Tendsto (fun n ↦ f n b) atTop (𝓝 0) := by
  obtain ⟨E, _, hz, h⟩ := exists_conull_tendsto_zero_of_measurable_of_summable_integrals f
    (fun _ ↦ Measurable.of_discrete) hs
  intro b
  apply h b
  by_contra hn
  have hle := measure_mono (μ := Measure.count) (singleton_subset_iff.mpr hn : {b} ⊆ Eᶜ)
  simp [hz] at hle
