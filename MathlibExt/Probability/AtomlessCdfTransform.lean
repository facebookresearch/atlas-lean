/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Quantile
import MathlibExt.Probability.CdfContinuityPoints

/-! # Uniform rescaling by an atomless distribution function -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace ProbabilityTheory

/-- For an atomless probability measure on the real line, its cumulative distribution function
pushes it forward to Lebesgue measure restricted to the closed unit interval. The distribution
may have gaps in its support: no strict monotonicity of the distribution function is assumed.

Sources: Kim, Pass and Schneider, *Optimal transport and barycenters for dendritic measures*,
Definition 2.1, https://doi.org/10.2140/paa.2020.2.581. The atomless version is proved here. -/
theorem map_cdf_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    μ.map (cdf μ) = volume.restrict (Icc (0 : ℝ) 1) := by
  have hc : Continuous (cdf μ) := continuous_iff_continuousAt.mpr fun x ↦
    (MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero
      μ x).mpr (measure_singleton x)
  calc
    μ.map (cdf μ) = ((volume.restrict (Icc (0 : ℝ) 1)).map (cdfQuantile μ)).map (cdf μ) := by
      rw [map_cdfQuantile_restrict_Icc]
    _ = (volume.restrict (Icc (0 : ℝ) 1)).map ((cdf μ) ∘ cdfQuantile μ) :=
      Measure.map_map hc.measurable (measurable_cdfQuantile μ)
    _ = (volume.restrict (Icc (0 : ℝ) 1)).map id := by
      apply Measure.map_congr
      rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc : Ioo (0 : ℝ) 1 =ᵐ[volume] Icc 0 1)]
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with u hu
      exact cdf_cdfQuantile_eq_of_continuous μ hc hu
    _ = _ := Measure.map_id

end ProbabilityTheory
