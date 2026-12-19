/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.HellingerDistance
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! # Contraction of Hellinger distance under a measurable observation -/

@[expose] public section

namespace MathlibExt.Probability.HellingerDistance

open MeasureTheory Set
open scoped ENNReal

private theorem hellingerDist_of_ac {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≪ ν) :
    hellingerDist μ ν = √((1 / 2 : ℝ) * ∫ x, (√((μ.rnDeriv ν x).toReal) - 1) ^ 2 ∂ν) := by
  have H := hellingerDist_withDensity (ρ := ν) (Measure.measurable_rnDeriv μ ν)
    (g := (1 : X → ℝ≥0∞)) measurable_const (Measure.rnDeriv_ne_top μ ν)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.one_ne_top)
  simpa only [Measure.withDensity_rnDeriv_eq _ _ h, withDensity_one, Pi.one_apply,
    ENNReal.toReal_one, Real.sqrt_one] using H

/-- For finite measures `μ ≪ ν` on a measurable space and a measurable map `g` into another
measurable space, the Hellinger distance between the image measures is no greater than that
between the original measures. Injectivity is not required.
Sources: derived by conditional Jensen for the convex generator `(√t - 1)²`; see Csiszár and
Shields, *Information Theory and Statistics: A Tutorial* (2004), §4, information monotonicity.
-/
theorem hellingerDist_map_le_of_ac {X Y : Type*} [MeasurableSpace X] [m : MeasurableSpace Y]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≪ ν) {g : X → Y}
    (hg : Measurable g) : hellingerDist (μ.map g) (ν.map g) ≤ hellingerDist μ ν := by
  let f := fun t : ℝ ↦ (√t - 1) ^ 2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hc : ConvexOn ℝ (Ici 0) f := by
    refine (((convexOn_id (convex_Ici 0)).add (convexOn_const 1 (convex_Ici 0))).sub
      (Real.strictConcaveOn_sqrt.concaveOn.add Real.strictConcaveOn_sqrt.concaveOn)).congr ?_
    intro t ht
    change t + 1 - (√t + √t) = (√t - 1) ^ 2
    nlinarith [Real.sq_sqrt ht]
  let d := fun x ↦ (μ.rnDeriv ν x).toReal
  have hd : Integrable d ν := Measure.integrable_toReal_rnDeriv
  have hi : Integrable (fun x ↦ f (d x)) ν := by
    have hm : Measurable d := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
    refine (hd.add (integrable_const (1 : ℝ))).mono' (hf.measurable.comp hm).aestronglyMeasurable ?_
    refine .of_forall fun x ↦ ?_
    change ‖(√(d x) - 1) ^ 2‖ ≤ d x + 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hn : 0 ≤ d x := ENNReal.toReal_nonneg
    nlinarith [Real.sq_sqrt hn, Real.sqrt_nonneg (d x)]
  have H := hc.comp_rnDeriv_map_le h hg hf.stronglyMeasurable hf.continuousWithinAt hi
  have I := hc.integrable_comp_rnDeriv_map h hg hf.stronglyMeasurable hf.continuousWithinAt hi
  rw [hellingerDist_of_ac (h.map hg), hellingerDist_of_ac h]
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change (∫ y, f (((μ.map g).rnDeriv (ν.map g) y).toReal) ∂(ν.map g)) ≤ ∫ x, f (d x) ∂ν
  rw [integral_map hg.aemeasurable I.aestronglyMeasurable]
  exact (integral_mono_ae (I.comp_measurable hg) integrable_condExp H).trans_eq
    (integral_condExp hg.comap_le)

end MathlibExt.Probability.HellingerDistance
