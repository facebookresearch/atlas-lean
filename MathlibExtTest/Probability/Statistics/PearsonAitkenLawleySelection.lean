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

-- The first-coordinate masses change from 1/2 each to 1/4 and 3/4.
private theorem weighted_atom (i : Bool) : weight (encode i) * fair {i} = biased {i} := by
  rw [show fair {i} = _ from coin_singleton _ _ i,
    show biased {i} = _ from coin_singleton _ _ i]
  cases i
  · have h : (1 / 2 : ℝ≥0) * (1 / 2) = 1 / 4 := by
      apply NNReal.eq
      push_cast
      norm_num
    simpa only [weight, encode, Bool.false_eq_true, ite_false, zero_ne_one, ENNReal.coe_mul] using
      congrArg ((↑) : ℝ≥0 → ℝ≥0∞) h
  · have h : (3 / 2 : ℝ≥0) * (1 / 2) = 3 / 4 := by
      apply NNReal.eq
      push_cast
      norm_num
    simpa only [weight, encode, ite_true, ENNReal.coe_mul] using
      congrArg ((↑) : ℝ≥0 → ℝ≥0∞) h

private noncomputable abbrev base : Measure (Bool × Bool) := fair.prod fair

-- Evaluate `selectedMeasure` on each of the four atoms using its measurable-set API.
private theorem selected_eq : selectedMeasure base xCoord weight = biased.prod fair := by
  apply Measure.ext_of_singleton
  rintro ⟨i, j⟩
  rw [selectedMeasure_apply base xCoord weight (measurableSet_singleton _), lintegral_singleton]
  have hpair : ({(i, j)} : Set (Bool × Bool)) = {i} ×ˢ {j} := Set.singleton_prod_singleton.symm
  rw [hpair, Measure.prod_prod, Measure.prod_prod, ← mul_assoc]
  exact congrArg (· * fair {j}) (weighted_atom i)

-- The computed four-point law has a biased first coordinate and the original fair second one.
example : IndepFun xCoord eCoord (selectedMeasure base xCoord weight) ∧
    (selectedMeasure base xCoord weight).map eCoord = base.map eCoord := by
  rw [selected_eq]
  refine ⟨indepFun_prod measurable_encode measurable_encode, ?_⟩
  simp only [eCoord, ← Measure.map_map measurable_encode measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul]

-- Client of the public theorem on the same nonconstant selection density.
example : IndepFun xCoord eCoord (selectedMeasure base xCoord weight) ∧
    (selectedMeasure base xCoord weight).map eCoord = base.map eCoord := by
  apply indepFun_and_map_residual_selected base xCoord eCoord weight
    (measurable_encode.comp measurable_fst) (measurable_encode.comp measurable_snd)
    measurable_weight (indepFun_prod measurable_encode measurable_encode)
  have hmass := selectedMeasure_apply base xCoord weight MeasurableSet.univ
  rw [selected_eq, measure_univ, Measure.restrict_univ] at hmass
  exact hmass.symm

end MathlibExtTest.Probability.Statistics.PearsonAitkenLawleySelection
