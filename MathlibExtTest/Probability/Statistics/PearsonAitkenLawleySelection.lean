/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.PearsonAitkenLawleySelection
import Mathlib.Tactic.NormNum

/-! # Tests for selection on the regressors -/

namespace MathlibExtTest.Probability.Statistics.PearsonAitkenLawleySelection

open MeasureTheory ProbabilityTheory Set
open WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted
open scoped ENNReal NNReal

private noncomputable def coin (a b : ℝ≥0) : Measure Bool :=
  (a : ℝ≥0∞) • Measure.dirac false + (b : ℝ≥0∞) • Measure.dirac true

private theorem coin_univ (a b : ℝ≥0) : coin a b univ = ↑(a + b) := by
  simp [coin, ENNReal.coe_add]

private theorem coin_singleton (a b : ℝ≥0) (i : Bool) :
    coin a b {i} = ↑(if i then b else a) := by
  cases i <;> simp [coin, Measure.dirac_apply']

private noncomputable abbrev fair : Measure Bool := coin (1 / 2) (1 / 2)
private noncomputable abbrev biased : Measure Bool := coin (1 / 4) (3 / 4)

local instance : IsProbabilityMeasure fair := ⟨by rw [coin_univ]; norm_cast; norm_num⟩
local instance : IsProbabilityMeasure biased := ⟨by rw [coin_univ]; norm_cast; norm_num⟩

private noncomputable def encode (i : Bool) : Fin 1 → ℝ := fun _ ↦ if i then 1 else 0

private theorem measurable_encode : Measurable encode := measurable_of_countable encode

private noncomputable def weight (x : Fin 1 → ℝ) : ℝ≥0∞ :=
  if x 0 = 1 then ((3 / 2 : ℝ≥0) : ℝ≥0∞) else ((1 / 2 : ℝ≥0) : ℝ≥0∞)

private theorem measurable_weight : Measurable weight := by
  classical
  have hs : MeasurableSet ((fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' ({1} : Set ℝ)) :=
    (measurable_pi_apply (0 : Fin 1)) (measurableSet_singleton (1 : ℝ))
  exact measurable_const.piecewise hs measurable_const

private noncomputable def xCoord : Bool × Bool → Fin 1 → ℝ := encode ∘ Prod.fst
private noncomputable def eCoord : Bool × Bool → Fin 1 → ℝ := encode ∘ Prod.snd

-- Compute the two atom masses from the weights and the original masses, without the new theorem.
private theorem tilted_coin : fair.withDensity (weight ∘ encode) = biased := by
  apply Measure.ext_of_singleton
  intro i
  rw [withDensity_apply _ (measurableSet_singleton i), lintegral_singleton,
    show fair {i} = _ from coin_singleton _ _ i,
    show biased {i} = _ from coin_singleton _ _ i]
  cases i
  · have h : (1 / 2 : ℝ≥0) * (1 / 2) = 1 / 4 := by
      apply NNReal.eq
      push_cast
      norm_num
    simpa only [Function.comp_apply, weight, encode, Bool.false_eq_true, ite_false, zero_ne_one,
      ENNReal.coe_mul] using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) h
  · have h : (3 / 2 : ℝ≥0) * (1 / 2) = 3 / 4 := by
      apply NNReal.eq
      push_cast
      norm_num
    simpa only [Function.comp_apply, weight, encode, ite_true, ENNReal.coe_mul] using
      congrArg ((↑) : ℝ≥0 → ℝ≥0∞) h

private noncomputable abbrev base : Measure (Bool × Bool) := fair.prod fair
private noncomputable abbrev tilted : Measure (Bool × Bool) :=
  base.withDensity (fun ω ↦ weight (xCoord ω))

private theorem tilted_eq : tilted = biased.prod fair := by
  rw [← tilted_coin]
  simpa only [tilted, xCoord, Function.comp_apply] using
    (prod_withDensity_left (μ := fair) (ν := fair)
      (measurable_weight.comp measurable_encode)).symm

-- The computed four-point law has a biased first coordinate and the original fair second one.
example : IndepFun xCoord eCoord tilted ∧ tilted.map eCoord = base.map eCoord := by
  rw [tilted_eq]
  refine ⟨indepFun_prod measurable_encode measurable_encode, ?_⟩
  simp only [eCoord, ← Measure.map_map measurable_encode measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul]

-- Client of the public theorem on the same nonconstant selection density.
example : IndepFun xCoord eCoord (selectedMeasure base xCoord weight) ∧
    (selectedMeasure base xCoord weight).map eCoord = base.map eCoord := by
  apply indepFun_and_map_residual_selected base xCoord eCoord weight
    (measurable_encode.comp measurable_fst) (measurable_encode.comp measurable_snd)
    measurable_weight (indepFun_prod measurable_encode measurable_encode)
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
  change tilted univ = 1
  rw [tilted_eq, measure_univ]

end MathlibExtTest.Probability.Statistics.PearsonAitkenLawleySelection
