/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Beta
import MathlibExt.Analysis.SpecialFunctions.Gamma.Measurable

/-!
# The beta law as a function of its parameters

Mathlib's beta law `betaMeasure a b` is defined for all real `a, b`, by the density `betaPDF a b`
with respect to Lebesgue measure; it is a probability measure when `a, b > 0`. The density is
jointly measurable in `(a, b)` and the point, so the law depends measurably on `(a, b)` for the
Giry σ-algebra on `Measure ℝ`: a Markov kernel whose values are beta laws can take parameters
that depend measurably on the point. Every beta law is carried by the open interval `(0, 1)`.

## Main results

* `ProbabilityTheory.measurable_betaPDF_uncurry`, `ProbabilityTheory.measurable_betaMeasure`;
* `ProbabilityTheory.ae_mem_Ioo_betaMeasure`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- The Beta density `betaPDF a b x` is jointly measurable in the parameters `(a, b)` and the
point `x`. -/
theorem measurable_betaPDF_uncurry :
    Measurable fun p : (ℝ × ℝ) × ℝ ↦ betaPDF p.1.1 p.1.2 p.2 := by
  unfold betaPDF betaPDFReal beta
  refine ENNReal.measurable_ofReal.comp (Measurable.ite ?_ (by fun_prop) measurable_const)
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_const)

/-- The Beta law `betaMeasure a b` depends measurably on its parameters `(a, b)`, for the Giry
σ-algebra on `Measure ℝ`. This holds for all real `a, b`, including those for which
`betaMeasure a b` is not a probability measure. -/
theorem measurable_betaMeasure : Measurable fun p : ℝ × ℝ ↦ betaMeasure p.1 p.2 := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [betaMeasure, withDensity_apply _ hs, ← lintegral_indicator hs]
  exact (measurable_betaPDF_uncurry.indicator (measurable_snd hs)).lintegral_prod_right'

/-- Almost every point of `Beta(a, b)` lies in the open interval `(0, 1)`, for all real `a, b`
(the density vanishes outside it). -/
theorem ae_mem_Ioo_betaMeasure (a b : ℝ) : ∀ᵐ x ∂betaMeasure a b, x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs : MeasurableSet {x : ℝ | ¬x ∈ Set.Ioo (0 : ℝ) 1} := measurableSet_Ioo.compl
  rw [ae_iff, betaMeasure, withDensity_apply _ hs]
  refine (setLIntegral_congr_fun hs fun x hx ↦ ?_).trans lintegral_zero
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hx | hx
  · exact betaPDF_eq_zero_of_nonpos hx
  · exact betaPDF_eq_zero_of_one_le hx

end ProbabilityTheory
