/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Measure.ProbabilityMeasureEmbedding

/-!
# Tests for pushing probability measures forward along an embedding

The inclusion of the open unit interval into `ℝ` is an embedding whose image is not closed, so it
lies outside Mathlib's closed-embedding case.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace MathlibExtTest.MeasureTheory.Measure.ProbabilityMeasureEmbedding

/-- Pushing forward along the inclusion of `(0, 1)` into `ℝ` embeds the probability measures. -/
example : IsEmbedding (fun p : ProbabilityMeasure (Set.Ioo (0 : ℝ) 1) ↦ p.map Subtype.val) :=
  ProbabilityMeasure.isEmbedding_map IsEmbedding.subtypeVal

/-- Probability measures on `(0, 1)` with the same law in `ℝ` are equal. -/
example (p q : ProbabilityMeasure (Set.Ioo (0 : ℝ) 1))
    (h : p.map Subtype.val = q.map Subtype.val) : p = q :=
  (ProbabilityMeasure.isEmbedding_map IsEmbedding.subtypeVal).injective h

/-- Convergence in distribution on `(0, 1)` is convergence in distribution of the laws in `ℝ`. -/
example (ps : ℕ → ProbabilityMeasure (Set.Ioo (0 : ℝ) 1))
    (p : ProbabilityMeasure (Set.Ioo (0 : ℝ) 1)) :
    Tendsto (fun n ↦ (ps n).map Subtype.val) atTop (𝓝 (p.map Subtype.val)) ↔
      Tendsto ps atTop (𝓝 p) :=
  (ProbabilityMeasure.isEmbedding_map IsEmbedding.subtypeVal).isInducing.tendsto_nhds_iff.symm

end MathlibExtTest.MeasureTheory.Measure.ProbabilityMeasureEmbedding
