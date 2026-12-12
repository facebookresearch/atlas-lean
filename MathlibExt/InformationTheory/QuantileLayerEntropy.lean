/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Quantile
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Differential entropy under quantile layering -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace InformationTheory

private theorem mulLog_mul (a b : ℝ) :
    (a * b) * Real.log (a * b) = a * (b * Real.log b) + b * (a * Real.log a) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [Real.log_mul ha hb]
  ring

/-- Suppose the joint density on real depth and a horizontal space of s-finite reference measure
`ξ` factors as `v(y) p(y,x)`, with nonnegative measurable densities `v,p`. Suppose `v` is the
Lebesgue density of a probability `η`, and the horizontal density integrates to one for
Lebesgue-almost every depth. If `v p log p` and `p v log v` are absolutely integrable on the
product, then the joint integral of `f log f` is the marginal integral of `v log v` plus the
uniform-level integral of the entropy of `p(Qη(l),·)`, where `Qη` is the depth quantile.

Sources: Kim, Pass and Schneider, *Optimal transport and barycenters for dendritic measures*,
Proposition 4.1, https://doi.org/10.2140/paa.2020.2.581; the s-finite horizontal reference
measure and explicit absolute integrability conditions are used here. -/
theorem entropy_eq_quantileLayerIntegral_add {X : Type*} [MeasurableSpace X]
    (ξ : Measure X) [SFinite ξ] (v : ℝ → ℝ≥0) (p : ℝ × X → ℝ≥0)
    (hv : Measurable v) (hp : Measurable p)
    (η : Measure ℝ) [IsProbabilityMeasure η]
    (hη : η = volume.withDensity fun y ↦ (v y : ℝ≥0∞))
    (hm : ∀ᵐ y ∂(volume : Measure ℝ), ∫ x, (p (y, x) : ℝ) ∂ξ = 1)
    (hc : Integrable (fun z : ℝ × X ↦ (v z.1 : ℝ) * (p z * Real.log (p z))) (volume.prod ξ))
    (hd : Integrable (fun z : ℝ × X ↦ (p z : ℝ) * (v z.1 * Real.log (v z.1))) (volume.prod ξ)) :
    (∫ z : ℝ × X, ((v z.1 : ℝ) * p z) * Real.log ((v z.1 : ℝ) * p z) ∂volume.prod ξ) =
      (∫ l in Icc (0 : ℝ) 1, ∫ x, (p (cdfQuantile η l, x) : ℝ) *
        Real.log (p (cdfQuantile η l, x)) ∂ξ) + ∫ y, (v y : ℝ) * Real.log (v y) := by
  let H : ℝ → ℝ := fun y ↦ ∫ x, (p (y, x) : ℝ) * Real.log (p (y, x)) ∂ξ
  have hH : StronglyMeasurable H :=
    (Real.continuous_mul_log.measurable.comp (NNReal.continuous_coe.measurable.comp hp)
      ).stronglyMeasurable.integral_prod_right'
  have hQ : (∫ l in Icc (0 : ℝ) 1, H (cdfQuantile η l)) = ∫ y, H y ∂η := by
    calc
      _ = ∫ y, H y ∂((volume.restrict (Icc (0 : ℝ) 1)).map (cdfQuantile η)) :=
        (integral_map (measurable_cdfQuantile η).aemeasurable hH.aestronglyMeasurable).symm
      _ = _ := by rw [map_cdfQuantile_restrict_Icc]
  change _ = (∫ l in Icc (0 : ℝ) 1, H (cdfQuantile η l)) + _
  rw [hQ, hη, integral_withDensity_eq_integral_smul hv H]
  simp only [mulLog_mul, integral_add hc hd]
  congr 1
  · rw [integral_prod _ hc]
    simp only [H, integral_const_mul, NNReal.smul_def, smul_eq_mul]
  · rw [integral_prod _ hd]
    apply integral_congr_ae
    filter_upwards [hm] with y hy
    rw [integral_mul_const, hy, one_mul]

/-- On the rectangle of horizontal width two and depth one, take the (unnormalized) Lebesgue
measure. Relative to Lebesgue measure restricted to the occupied intervals its joint density
is one, its depth density is two, and the horizontal probability density is one half. The
joint entropy integral is zero but the unweighted sum of level and marginal integrals is
`log 2`, so the probability-level formula does not extend to this measure of mass two.

Sources: counterexample derived here to dropping the probability normalization in Proposition 4.1
of Kim, Pass and Schneider, https://doi.org/10.2140/paa.2020.2.581. -/
theorem rectangle_entropy_mass_two :
    let σ := volume.restrict (Icc (0 : ℝ) 1)
    let ξ := volume.restrict (Icc (0 : ℝ) 2)
    let μ := σ.prod ξ
    μ.fst = (2 : ℝ≥0∞) • σ ∧
      (∫ _ : ℝ × ℝ, (1 : ℝ) * Real.log 1 ∂μ) = 0 ∧
      (∫ _ : ℝ, (∫ _ : ℝ, (2 : ℝ)⁻¹ * Real.log (2 : ℝ)⁻¹ ∂ξ) ∂σ) +
        (∫ _ : ℝ, (2 : ℝ) * Real.log 2 ∂σ) = Real.log 2 ∧ Real.log 2 ≠ 0 := by
  dsimp only
  refine ⟨?_, by simp, ?_, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'⟩
  · rw [Measure.fst, Measure.map_fst_prod]
    norm_num [Real.volume_Icc]
  · simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
      sub_zero, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), smul_eq_mul, Real.log_inv]
    ring

end InformationTheory
