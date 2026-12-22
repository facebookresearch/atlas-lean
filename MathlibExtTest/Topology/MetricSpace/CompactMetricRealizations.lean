/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.CompactMetricRealizations

/-! # Compact metrics: finite, countably infinite, continuum, and excluded examples -/

open Set Metric MeasureTheory Cardinal
open scoped Cardinal

namespace CompactMetricRealizationsTest

-- Finite includes the empty case: compactness does not demand an inhabited type.
example : ∃ d : MetricSpace Empty, @CompactSpace Empty d.toUniformSpace.toTopologicalSpace :=
  (exists_compact_metric_iff_cardinality Empty).2 (.inl inferInstance)

-- The naturals admit a compact metric, even though their ordinary discrete metric is not compact.
example : ∃ d : MetricSpace ℕ, @CompactSpace ℕ d.toUniformSpace.toTopologicalSpace :=
  (exists_compact_metric_iff_cardinality ℕ).2 (.inl inferInstance)

-- Cantor's theorem rules out any such metric on the power set of the real line.
example : ¬ ∃ d : MetricSpace (Set ℝ),
    @CompactSpace (Set ℝ) d.toUniformSpace.toTopologicalSpace := by
  intro h
  have hbig : 𝔠 < #(Set ℝ) := by simpa [mk_set, mk_real] using cantor (𝔠 : Cardinal.{0})
  rcases (exists_compact_metric_iff_cardinality (Set ℝ)).1 h with hc | he
  · exact (aleph0_lt_continuum.trans hbig).not_ge (mk_le_aleph0_iff.mpr hc)
  · exact hbig.ne' he

-- The trivial σ-algebra on two points cannot be the Borel σ-algebra of a metric, compact or not.
example : ¬ ∃ d : MetricSpace Bool, @CompactSpace Bool d.toUniformSpace.toTopologicalSpace ∧
    @borel Bool d.toUniformSpace.toTopologicalSpace = ⊥ := by
  intro h
  let _ : MeasurableSpace Bool := ⊥
  have : StandardBorelSpace Bool := (exists_compact_metric_iff_standardBorel Bool).1 h
  have hs : @MeasurableSet Bool ⊥ {true} := measurableSet_singleton true
  rcases MeasurableSpace.measurableSet_bot_iff.mp hs with he | he
  · have hm : true ∈ ({true} : Set Bool) := mem_singleton true
    rw [he] at hm
    exact hm
  · have hm : false ∈ ({true} : Set Bool) := he.symm ▸ mem_univ false
    exact Bool.noConfusion (mem_singleton_iff.mp hm)

-- The countably infinite discrete Borel space can keep every subset measurable.
example : ∃ d : MetricSpace ℕ, @CompactSpace ℕ d.toUniformSpace.toTopologicalSpace ∧
    @borel ℕ d.toUniformSpace.toTopologicalSpace = ⊤ := by
  obtain ⟨d, hc, he⟩ := (exists_compact_metric_iff_standardBorel ℕ).2 inferInstance
  exact ⟨d, hc, he.trans (by rfl)⟩

-- The source's entire real set is compact in the new metric, not in the usual topology.
example : let t := (inferInstance : TopologicalSpace ℝ)
          ∃ d : MetricSpace ℝ, @IsCompact ℝ d.toUniformSpace.toTopologicalSpace univ ∧
            @borel ℝ d.toUniformSpace.toTopologicalSpace = @borel ℝ t ∧
            ¬ @IsCompact ℝ t univ := by
  let t := (inferInstance : TopologicalSpace ℝ)
  obtain ⟨d, hc, he, _⟩ := exists_compact_metric_real_same_borel
  refine ⟨d, @isCompact_univ ℝ d.toUniformSpace.toTopologicalSpace hc, he, ?_⟩
  intro hu
  exact (@not_compactSpace_iff ℝ t).2 (inferInstanceAs (@NoncompactSpace ℝ t))
    ((@isCompact_univ_iff ℝ t).mp hu)

end CompactMetricRealizationsTest
