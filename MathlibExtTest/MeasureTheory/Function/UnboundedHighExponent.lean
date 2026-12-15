/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.UnboundedHighExponent
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Constructions.UnitInterval

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology unitInterval

-- The unit interval needs no boundedness or finite-moment assumption on its measurable test.
example (f : I → ℝ) (hf : Measurable f) :
    Tendsto (fun p : ℝ≥0 ↦ eLpNorm f p volume) atTop (𝓝 (eLpNorm f ∞ volume)) :=
  tendsto_eLpNorm_highExponent_finiteMeasure hf.aestronglyMeasurable

-- The coordinate on counting measure has infinite essential supremum: no natural is negligible.
example : Tendsto (fun p : ℝ≥0 ↦ eLpNorm (fun n : ℕ ↦ (n : ℝ)) p Measure.count) atTop (𝓝 ∞) := by
  have hm : AEStronglyMeasurable (fun n : ℕ ↦ (n : ℝ)) Measure.count :=
    Measurable.of_discrete.aestronglyMeasurable
  apply tendsto_eLpNorm_top_of_infinite_essSup hm
  rw [eLpNorm_exponent_top hm]
  by_contra h
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h
  have hle := Measure.ae_count_iff.mp (ae_le_eLpNormEssSup (f := fun n : ℕ ↦ (n : ℝ))
    (μ := Measure.count)) n
  exact hn.not_ge (by simpa using hle)

-- On an infinite measure space a bounded function need not satisfy the finite-measure conclusion.
example : ¬Tendsto (fun p : ℝ≥0 ↦ eLpNorm (fun _ : ℕ ↦ (1 : ℝ)) p Measure.count) atTop
    (𝓝 (eLpNorm (fun _ : ℕ ↦ (1 : ℝ)) ∞ Measure.count)) := by
  have hμ : (Measure.count : Measure ℕ) ≠ 0 := by
    intro h
    have := congrArg (fun μ : Measure ℕ ↦ μ {0}) h
    simp at this
  have htop : eLpNorm (fun _ : ℕ ↦ (1 : ℝ)) ∞ Measure.count = 1 := by
    rw [eLpNorm_exponent_top aestronglyMeasurable_const, eLpNormEssSup_const 1 hμ]; simp
  have ht : Tendsto (fun p : ℝ≥0 ↦ eLpNorm (fun _ : ℕ ↦ (1 : ℝ)) p Measure.count) atTop (𝓝 ∞) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with p hp
    rw [eLpNorm_const 1 (ENNReal.coe_pos.mpr hp).ne' hμ, Measure.count_univ]
    simp [ENNReal.top_rpow_of_pos (inv_pos.mpr (NNReal.coe_pos.mpr hp))]
  intro h
  rw [htop] at h
  exact ENNReal.one_ne_top (tendsto_nhds_unique h ht)
