/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.DyadicSpikeMajorant
import Mathlib.MeasureTheory.Measure.Count

open Set Filter MeasureTheory
open scoped ENNReal Topology

-- At an atom the criterion bounds the ordinary sum of the values at that atom.
example (F : ℕ → Bool → ℝ≥0∞) (hd : ∀ i j, F i true ≠ 0 → F j true ≠ 0 → i = j)
    (B : ℝ≥0∞) (hB : B < ∞) (h : ∀ n, F n true ≤ B) : (∑' n, F n true) < ∞ := by
  have hh := (exists_finite_lintegral_majorant_iff_of_disjoint (μ := Measure.dirac true)
    (F := F) (fun n ↦ Measurable.of_discrete.aemeasurable) (by simpa using hd)).mp
    ⟨fun _ ↦ B, aemeasurable_const, by simpa using hB, fun n ↦ by
      change ∀ᵐ x ∂Measure.dirac true, F n x ≤ B
      simpa using h n⟩
  simpa using hh

-- In the reverse direction a finite total sum yields a pointwise envelope under counting measure.
example (F : ℕ → ℕ → ℝ≥0∞) (hd : ∀ x i j, F i x ≠ 0 → F j x ≠ 0 → i = j)
    (hs : (∑' n, ∫⁻ x, F n x ∂Measure.count) < ∞) :
    ∃ G : ℕ → ℝ≥0∞, (∫⁻ x, G x ∂Measure.count) < ∞ ∧ ∀ n x, F n x ≤ G x := by
  obtain ⟨G, _, hG, hb⟩ := (exists_finite_lintegral_majorant_iff_of_disjoint
    (fun n ↦ (Measurable.of_discrete : Measurable (F n)).aemeasurable)
    (Eventually.of_forall hd)).mpr hs
  exact ⟨G, hG, fun n ↦ Measure.ae_count_iff.mp (hb n)⟩

-- The first spike has height two strictly inside its shell but not at the shared endpoint.
example : dyadicHarmonicSpike 0 (3 / 8) = 2 ∧ dyadicHarmonicSpike 0 (1 / 4) = 0 := by
  norm_num [dyadicHarmonicSpike, indicator_apply, mem_Ioo]

-- Even the weaker textbook exclusion of a majorant at every point follows from the a.e. version.
example : ¬∃ G : ℝ → ℝ, Integrable G ∧ ∀ n x, dyadicHarmonicSpike n x ≤ G x := by
  rintro ⟨G, hG, hb⟩
  exact dyadicHarmonicSpike_no_majorant.2.2.2.2 ⟨G, hG, fun n ↦ Eventually.of_forall (hb n)⟩

-- Both forms of decay hold for the very same sequence that lacks a common integrable majorant.
example : Tendsto (fun n ↦ dyadicHarmonicSpike n (1 / 8)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∫ x, dyadicHarmonicSpike n x) atTop (𝓝 0) :=
  ⟨dyadicHarmonicSpike_no_majorant.2.2.1 _, dyadicHarmonicSpike_no_majorant.2.2.2.1⟩
