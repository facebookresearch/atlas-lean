/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.UniversalLearningRates

/-!
# Universal learning rate tests

The class whose only concept is constantly `true` on the reals is measurable, and a
distribution with labels `true` almost surely is realizable by it. The constant learner
predicting `true` has learning curve zero on every realizable distribution, so the class is
learnable at every rate. For the rate `R n = 1 / (n + 1)`, which is positive, that curve is
below `C * scaledRate R c n` for all `C, c > 0` and every `n`, so the class is not "not
learnable faster than" that rate, and therefore it does not require arbitrarily slow rates.
-/

open MeasureTheory Filter
open CSLibExt.MachineLearning CSLibExt.MachineLearning.UniversalLearning

namespace CSLibExtTest.MachineLearning.UniversalLearningRates

-- The class whose only concept is constantly `true`.
private abbrev H₁ : Set (ℝ → Bool) := {fun _ => true}

private theorem measurable_H₁ :
    ∃ (Θ : Type) (_ : TopologicalSpace Θ) (_ : PolishSpace Θ) (_ : MeasurableSpace Θ)
      (_ : BorelSpace Θ) (h : Θ × ℝ → Bool), Measurable h ∧
        H₁ = Set.range fun θ x => h (θ, x) :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, fun _ => true,
    measurable_const, (Set.range_const (ι := ℝ) (c := fun _ : ℝ => true)).symm⟩

-- The learner that always predicts `true`.
private def constLearner : LearningRule ℝ := fun _ _ => true

private theorem isLearner_constLearner : IsLearner constLearner :=
  fun _ _ _ => measurable_const.nullMeasurable

-- On a distribution realizable by the class, the constant learner has learning curve at most
-- zero.
private theorem learningCurve_constLearner_le_zero (P : ProbabilityMeasure (ℝ × Bool))
    (hP : IsRealizable H₁ P) (n : ℕ) : learningCurve constLearner P n ≤ 0 := by
  have hpe : ENNReal.ofReal (predictionError P fun _ => true) = 0 := by
    refine le_antisymm ?_ zero_le
    rw [← hP]
    refine le_iInf fun f => ?_
    rw [Set.mem_singleton_iff.1 f.2]
  have h0 : predictionError P (fun _ => true) ≤ 0 := ENNReal.ofReal_eq_zero.1 hpe
  simpa [learningCurve, GeneralizationBounds.risk, constLearner] using h0

-- The rate `n ↦ 1 / (n + 1)`.
private noncomputable def harmonicRate : Rate :=
  ⟨fun n => 1 / ((n : ℝ) + 1), fun n => ⟨by positivity, by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩,
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

-- The class is learnable at every rate.
example (R : Rate) : (universalRates H₁ measurable_H₁).learnableAtRate R := by
  refine ⟨constLearner, isLearner_constLearner, fun P hP => ⟨1, one_pos, 1, one_pos, ?_⟩⟩
  intro n _
  have hR : 0 ≤ scaledRate R 1 n := (R.2.1 _).1
  linarith [learningCurve_constLearner_le_zero P hP n]

-- The class is not "not learnable faster than" the rate `R n = 1 / (n + 1)`: the constant
-- learner's curve, zero, is below `C * scaledRate R c n` for all `C, c > 0` and every `n`. So
-- the class does not require arbitrarily slow rates.
example : ¬(universalRates H₁ measurable_H₁).requiresArbitrarilySlowRates := by
  intro h
  obtain ⟨P, hP, C, hC, c, -, hfreq⟩ := h harmonicRate constLearner isLearner_constLearner
  obtain ⟨n, hn⟩ := hfreq.exists
  have hpos : 0 < scaledRate harmonicRate c n := by
    simp only [scaledRate, harmonicRate]
    positivity
  linarith [learningCurve_constLearner_le_zero P hP n, mul_pos hC hpos]

-- A distribution whose labels are `true` almost surely is realizable by the class.
example : IsRealizable H₁ ⟨Measure.dirac ((0 : ℝ), true), inferInstance⟩ := by
  refine le_antisymm ?_ zero_le
  refine (iInf_le _ ⟨fun _ => true, rfl⟩).trans ?_
  simp [predictionError, GeneralizationBounds.risk, zeroOneLoss, integral_dirac]

-- The optimal universal rate is learnability at the rate together with the lower bound.
example (R : Rate) : (universalRates H₁ measurable_H₁).optimalUniversalRate R ↔
    (universalRates H₁ measurable_H₁).learnableAtRate R ∧
      (universalRates H₁ measurable_H₁).notLearnableFasterThan R :=
  Iff.rfl

end CSLibExtTest.MachineLearning.UniversalLearningRates
