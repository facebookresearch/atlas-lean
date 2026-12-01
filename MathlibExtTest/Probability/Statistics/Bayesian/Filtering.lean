/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Bayesian.Filtering
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.BayesianFiltering

private def pointDensity (b x : Bool) : ℝ≥0∞ := if x = b then 1 else 0

private theorem lintegral_pointDensity (b : Bool) :
    (∫⁻ x, pointDensity b x ∂(Measure.count : Measure Bool)) = 1 := by
  rw [lintegral_count, tsum_fintype]
  cases b <;> simp [pointDensity]

-- The state starts at false, flips deterministically, and is observed without noise.
private def flipModel : DensityModel (Measure.count : Measure Bool) (Measure.count : Measure Bool)
    where
  prior := pointDensity false
  transition _ x := pointDensity (!x)
  observation _ x := pointDensity x
  prior_measurable := measurable_of_finite _
  transition_measurable _ := measurable_of_finite _
  observation_measurable _ := measurable_of_finite _
  prior_mass := lintegral_pointDensity false
  transition_mass _ x := lintegral_pointDensity (!x)
  observation_mass _ x := lintegral_pointDensity x

example : prediction (Measure.dirac false) (flipModel.transition 0) true = 1 := by
  rw [prediction, lintegral_dirac]
  rfl

example : prediction (Measure.dirac false) (flipModel.transition 0) false = 0 := by
  rw [prediction, lintegral_dirac]
  rfl

example : flipModel.evidence 0 (Measure.dirac true) false = 0 := by
  rw [DensityModel.evidence, prediction, lintegral_dirac]
  rfl

private theorem evidence_correct (n : ℕ) (b : Bool) :
    flipModel.evidence n (Measure.dirac b) b = 1 := by
  rw [DensityModel.evidence, prediction, lintegral_dirac]
  simp [flipModel, pointDensity]

example : IsProbabilityMeasure (flipModel.updatedLaw 0 (Measure.dirac true) true) :=
  flipModel.isProbabilityMeasure_updatedLaw _ _ _
    (by rw [evidence_correct]; exact one_ne_zero)
    (by rw [evidence_correct]; exact ENNReal.one_ne_top)

private theorem withDensity_pointDensity (m : Measure Bool) (b : Bool) :
    m.withDensity (pointDensity b) = m {b} • Measure.dirac b := by
  have h : pointDensity b = ({b} : Set Bool).indicator 1 := by
    funext x
    simp [pointDensity, Set.indicator]
  rw [h, withDensity_indicator_one (measurableSet_singleton b), Measure.restrict_singleton]

private theorem count_withDensity_pointDensity (b : Bool) :
    Measure.count.withDensity (pointDensity b) = Measure.dirac b := by
  rw [withDensity_pointDensity, Measure.count_singleton, one_smul]

private theorem prediction_flip (n : ℕ) (b : Bool) :
    flipModel.predictedLaw n (Measure.dirac b) = Measure.dirac (!b) := by
  rw [flipModel.predictedLaw_eq_withDensity, ← count_withDensity_pointDensity (!b)]
  congr 1
  funext x
  rw [prediction, lintegral_dirac]
  rfl

private theorem update_correct (n : ℕ) (b : Bool) :
    flipModel.updatedLaw n (Measure.dirac b) b = Measure.dirac b := by
  rw [DensityModel.updatedLaw, evidence_correct, inv_one, one_smul]
  change (Measure.dirac b).withDensity (fun x => pointDensity x b) = _
  have h : (fun x => pointDensity x b) = pointDensity b := by
    funext x
    simp [pointDensity, eq_comm]
  rw [h, withDensity_pointDensity, Measure.dirac_apply_of_mem (Set.mem_singleton b), one_smul]

-- Two updates distinguish indexing the observation before and after the transition.
example : flipModel.filteringLaw (fun n => n == 0) 2 = Measure.dirac false := by
  have hp : flipModel.priorLaw = Measure.dirac false := count_withDensity_pointDensity false
  rw [flipModel.filteringLaw_succ _ 1, flipModel.filteringLaw_succ _ 0,
    flipModel.filteringLaw_zero, hp, prediction_flip 0 false, Bool.not_false]
  rw [show ((0 : ℕ) == 0) = true by decide, show ((1 : ℕ) == 0) = false by decide,
    update_correct 0 true, prediction_flip 1 true, Bool.not_true, update_correct 1 false]

-- The totalized formula makes no probability claim on an impossible observation.
example : flipModel.updatedLaw 0 (Measure.dirac true) false Set.univ = 0 := by
  rw [DensityModel.updatedLaw, smul_apply, smul_eq_mul, DensityModel.weightedUpdate_univ]
  have h : flipModel.evidence 0 (Measure.dirac true) false = 0 := by
    rw [DensityModel.evidence, prediction, lintegral_dirac]
    rfl
  rw [h, mul_zero]

private noncomputable def uniformBool (_ : Bool) : ℝ≥0∞ := 1 / 2

private def noisyLikelihood (a b : ℝ≥0∞) (x y : Bool) : ℝ≥0∞ := if x = y then a else b

private noncomputable def noisyModel {a b : ℝ≥0∞} (hab : a + b = 1) :
    DensityModel (Measure.count : Measure Bool) (Measure.count : Measure Bool) where
  prior := uniformBool
  transition _ x := pointDensity x
  observation _ := noisyLikelihood a b
  prior_measurable := measurable_of_finite _
  transition_measurable _ := measurable_of_finite _
  observation_measurable _ := measurable_of_finite _
  prior_mass := by
    rw [lintegral_count, tsum_fintype, Fintype.sum_bool]
    exact ENNReal.add_halves 1
  transition_mass _ := lintegral_pointDensity
  observation_mass _ x := by
    rw [lintegral_count, tsum_fintype, Fintype.sum_bool]
    cases x
    · simpa [noisyLikelihood, add_comm] using hab
    · simpa [noisyLikelihood] using hab

private theorem evidence_half {a b : ℝ≥0∞} (hab : a + b = 1) :
    (noisyModel hab).evidence 0 (Measure.count.withDensity uniformBool) true = 1 / 2 := by
  rw [(noisyModel hab).evidence_withDensity 0 (measurable_of_finite _) true,
    lintegral_count, tsum_fintype, Fintype.sum_bool]
  change uniformBool true * noisyLikelihood a b true true +
    uniformBool false * noisyLikelihood a b false true = 1 / 2
  have htrue : noisyLikelihood a b true true = a := by simp [noisyLikelihood]
  have hfalse : noisyLikelihood a b false true = b := by simp [noisyLikelihood]
  rw [htrue, hfalse]
  change (1 : ℝ≥0∞) / 2 * a + (1 / 2) * b = 1 / 2
  rw [← mul_add, hab, mul_one]

-- A noisy observation reweights a uniform prediction. In particular, leaving the
-- prior unchanged or forgetting the normalizer would not produce these masses.
example {a b : ℝ≥0∞} (hab : a + b = 1) :
    let posterior := (noisyModel hab).updatedLaw 0 (Measure.count.withDensity uniformBool) true
    posterior {true} = a ∧ posterior {false} = b := by
  dsimp only
  have hu : (noisyModel hab).updatedLaw 0 (Measure.count.withDensity uniformBool) true =
      Measure.count.withDensity (fun x => noisyLikelihood a b x true) := by
    rw [(noisyModel hab).updatedLaw_withDensity 0 (measurable_of_finite _) true, evidence_half hab]
    congr 1
    funext x
    change ((1 : ℝ≥0∞) / 2)⁻¹ * ((1 / 2) * noisyLikelihood a b x true) = _
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have single (c : Bool) :
      (Measure.count.withDensity (fun x => noisyLikelihood a b x true)) {c} =
        noisyLikelihood a b c true := by
    rw [MeasureTheory.withDensity_apply _ (measurableSet_singleton c), Measure.restrict_singleton,
      Measure.count_singleton, one_smul, lintegral_dirac]
  rw [hu, single true, single false]
  simp [noisyLikelihood]

end ProbabilityTheory.BayesianFiltering
