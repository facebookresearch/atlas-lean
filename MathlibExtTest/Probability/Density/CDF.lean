/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Density.CDF
public import MathlibExt.Probability.CdfContinuityPoints

/-!
# Tests for the distribution function of a law with a density

The uniform density on `[0, 1]`: its distribution function, its derivative where the density is
continuous, and the recovery of the law from that derivative. The Dirac mass at `0` shows that the
converse needs a continuous distribution function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace MathlibExtTest.Probability.Density.CDF

/-- The uniform density on `[0, 1]`. -/
private noncomputable def g : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator 1

private theorem g_nonneg (x : ℝ) : 0 ≤ g x := indicator_nonneg (fun _ _ ↦ zero_le_one) x

private theorem g_integrable : Integrable g :=
  (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))

private theorem g_integral : ∫ x, g x = 1 := by
  simp [g, integral_indicator measurableSet_Icc]

/-- `g` is continuous off the endpoints `0` and `1`. -/
private theorem continuousAt_g {x : ℝ} (hx : x ∉ ({0, 1} : Set ℝ)) : ContinuousAt g x := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
  rcases lt_or_gt_of_ne hx.1 with h0 | h0
  · refine continuousAt_const.congr (f := fun _ ↦ (0 : ℝ)) ?_
    filter_upwards [Iio_mem_nhds h0] with y hy
    simp [g, indicator_of_notMem (fun h : y ∈ Icc (0 : ℝ) 1 ↦ (lt_irrefl _ (hy.trans_le h.1)))]
  rcases lt_or_gt_of_ne hx.2 with h1 | h1
  · refine continuousAt_const.congr (f := fun _ ↦ (1 : ℝ)) ?_
    filter_upwards [Ioo_mem_nhds h0 h1] with y hy
    simp [g, indicator_of_mem (Ioo_subset_Icc_self hy)]
  · refine continuousAt_const.congr (f := fun _ ↦ (0 : ℝ)) ?_
    filter_upwards [Ioi_mem_nhds h1] with y hy
    simp [g, indicator_of_notMem (fun h : y ∈ Icc (0 : ℝ) 1 ↦ (lt_irrefl _ (hy.trans_le h.2)))]

/-- Use: the uniform law on `[0, 1]` has distribution function `1 / 2` at `1 / 2`. -/
example : cdf (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (1 / 2) = 1 / 2 := by
  rw [cdf_withDensity_ofReal_eq_integral g_nonneg g_integrable g_integral, g,
    setIntegral_indicator measurableSet_Icc,
    show Iic (1 / 2 : ℝ) ∩ Icc 0 1 = Icc 0 (1 / 2) by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1, by linarith⟩]
  simp

/-- Use: the derivative of the uniform distribution function at `1 / 2` is the density `1`. -/
example : HasDerivAt (cdf (volume.withDensity fun x ↦ ENNReal.ofReal (g x))) 1 (1 / 2) := by
  have h := hasDerivAt_cdf_withDensity_ofReal g_nonneg g_integrable g_integral
    (x := 1 / 2) (continuousAt_g (by norm_num))
  have hg : g (1 / 2) = 1 := by
    rw [g, indicator_of_mem (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num), Pi.one_apply]
  rwa [hg] at h

/-- Use: the uniform law is recovered from the derivative of its distribution function, which
exists outside `{0, 1}`. -/
example :
    volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) = volume.withDensity fun x ↦
      ENNReal.ofReal (deriv (cdf (volume.withDensity fun x ↦ ENNReal.ofReal (g x))) x) := by
  set μ := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have : IsProbabilityMeasure μ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal g_integrable (Eventually.of_forall g_nonneg),
      g_integral, ENNReal.ofReal_one]
  refine eq_withDensity_deriv_cdf ?_ ((countable_singleton 1).insert 0) fun x hx ↦
    (hasDerivAt_cdf_withDensity_ofReal g_nonneg g_integrable g_integral
      (continuousAt_g hx)).differentiableAt
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rw [MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero]
  exact withDensity_absolutelyContinuous _ _ Real.volume_singleton

private theorem cdf_dirac_zero (y : ℝ) :
    cdf (Measure.dirac (0 : ℝ)) y = if 0 ≤ y then 1 else 0 := by
  rw [cdf_eq_real, Measure.dirac_real_apply, indicator_apply]
  by_cases h : (0 : ℝ) ≤ y <;> simp [h]

/-- Boundary: the converse needs a continuous distribution function. The Dirac mass at `0` has a
distribution function with derivative `0` off `0`, but it is not the zero measure. -/
example : (Measure.dirac (0 : ℝ)) ≠ volume.withDensity fun x ↦
    ENNReal.ofReal (deriv (cdf (Measure.dirac (0 : ℝ))) x) := by
  intro h
  have hzero : (fun x ↦ ENNReal.ofReal (deriv (cdf (Measure.dirac (0 : ℝ))) x)) =ᵐ[volume] 0 := by
    have hne : ∀ᵐ x : ℝ, x ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with x hx
    have hloc : (cdf (Measure.dirac (0 : ℝ)) : ℝ → ℝ) =ᶠ[𝓝 x]
        fun _ ↦ cdf (Measure.dirac (0 : ℝ)) x := by
      rcases lt_or_gt_of_ne hx with hx | hx
      · filter_upwards [Iio_mem_nhds hx] with y hy
        simp [cdf_dirac_zero, hy.not_ge, hx.not_ge]
      · filter_upwards [Ioi_mem_nhds hx] with y hy
        simp [cdf_dirac_zero, hy.le, hx.le]
    simp [hloc.deriv_eq]
  rw [withDensity_congr_ae hzero, withDensity_zero] at h
  simpa using congrArg (fun ν : Measure ℝ ↦ ν univ) h

end MathlibExtTest.Probability.Density.CDF
