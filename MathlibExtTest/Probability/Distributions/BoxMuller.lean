/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BoxMuller

/-!
# Tests for the Box-Muller transform

The CDIS course's statement (Probabilités V, "Box-Muller"): the two coordinates are independent
standard Gaussian random variables; and the law of one coordinate in the measure form.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real

namespace MathlibExtTest.Probability.Distributions.BoxMuller

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}

/-- Use: if `U` and `V` are independent and uniform on `(0, 1)`, then
`X = √(-2 log U) cos(2πV)` and `Y = √(-2 log U) sin(2πV)` both have law `N(0, 1)` and are
independent. -/
example (hU : HasLaw U (volume.restrict (Ioo (0 : ℝ) 1)) P)
    (hV : HasLaw V (volume.restrict (Ioo (0 : ℝ) 1)) P) (hUV : IndepFun U V P) :
    HasLaw (fun ω ↦ √(-2 * log (U ω)) * cos (2 * π * V ω)) (gaussianReal 0 1) P ∧
      HasLaw (fun ω ↦ √(-2 * log (U ω)) * sin (2 * π * V ω)) (gaussianReal 0 1) P ∧
      IndepFun (fun ω ↦ √(-2 * log (U ω)) * cos (2 * π * V ω))
        (fun ω ↦ √(-2 * log (U ω)) * sin (2 * π * V ω)) P := by
  have h := hasLaw_boxMuller hU hV hUV
  have hfst : HasLaw Prod.fst (gaussianReal 0 1) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hsnd : HasLaw Prod.snd (gaussianReal 0 1) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hX : HasLaw (fun ω ↦ √(-2 * log (U ω)) * cos (2 * π * V ω)) (gaussianReal 0 1) P :=
    hfst.fun_comp h
  have hY : HasLaw (fun ω ↦ √(-2 * log (U ω)) * sin (2 * π * V ω)) (gaussianReal 0 1) P :=
    hsnd.fun_comp h
  refine ⟨hX, hY, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hX.map_eq,
    hY.map_eq]
  exact h.map_eq

/-- Use (one coordinate of the measure form): the first coordinate of the Box-Muller map sends the
uniform law on the open unit square to the standard Gaussian law. -/
example : (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)).map (fun p ↦ (boxMuller p).1) =
    gaussianReal 0 1 := by
  rw [show (fun p ↦ (boxMuller p).1) = Prod.fst ∘ boxMuller from rfl,
    ← Measure.map_map measurable_fst measurable_boxMuller, map_boxMuller, Measure.map_fst_prod,
    measure_univ, one_smul]

end MathlibExtTest.Probability.Distributions.BoxMuller
