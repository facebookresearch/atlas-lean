/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.PrescribedInfiniteSlope

open Set MeasureTheory Filter
open scoped Topology

-- Recover the exercise's incremental quotient on a null set in the unit interval, including
-- possible endpoints. The witness is on the whole line, so the limit is even two-sided there.
example {A : Set ℝ} (hn : volume A = 0) : ∃ F : ℝ → ℝ, StrictMonoOn F (Icc 0 1) ∧
    AbsolutelyContinuousOnInterval F 0 1 ∧ ∀ x ∈ A ∩ Icc 0 1,
      Tendsto (fun h ↦ (F (x + h) - F x) / h) (𝓝[≠] (0 : ℝ)) atTop := by
  obtain ⟨F, hF, hAC, hS⟩ := (volume_eq_zero_iff_exists_strictMono_infinite_slope A).mp hn
  refine ⟨F, hF.strictMonoOn _, hAC 0 1, fun x hx ↦ ?_⟩
  have hshift : Tendsto (fun h : ℝ ↦ x + h) (𝓝[≠] 0) (𝓝[≠] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hid : Tendsto id (𝓝[≠] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.const_add x
    · filter_upwards [self_mem_nhdsWithin] with h hh
      simpa using hh
  simpa [Function.comp_def, slope_def_field] using (hS x hx.1).comp hshift

-- Even the dense, unbounded set of rational points can be prescribed simultaneously.
example : ∃ F : ℝ → ℝ, StrictMono F ∧ ∀ q : ℚ, Tendsto (slope F (q : ℝ)) (𝓝[≠] (q : ℝ)) atTop := by
  let A := range (fun q : ℚ ↦ (q : ℝ))
  obtain ⟨F, hs, _, h⟩ := (volume_eq_zero_iff_exists_strictMono_infinite_slope A).mp
    ((countable_range _).measure_zero volume)
  exact ⟨F, hs, fun q ↦ h _ (mem_range_self q)⟩

-- No witness can have infinite slope throughout an interval of positive length.
example : ¬∃ F : ℝ → ℝ, StrictMono F ∧ (∀ a b, AbsolutelyContinuousOnInterval F a b) ∧
    ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (slope F x) (𝓝[≠] x) atTop := by
  intro h
  have hz := (volume_eq_zero_iff_exists_strictMono_infinite_slope _).mpr h
  simp at hz
