/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.ExpectedGeneralizationError
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Tests for the expected generalization error of a randomized learning algorithm

Examples are Boolean labels, `true` with probability `1/4`, and the loss is the 0-1 loss.
A learner that guesses a fair coin whatever its sample has expected generalization error `0`.
A learner that memorizes its single example always has empirical risk `0`, while its hypothesis
has the law of the labels: its expected generalization error is `2 · (1/4) · (3/4) = 3/8`. By the
ghost-sample identity, `3/8` is also the expected loss of an independent hypothesis of the same
law on an independent example.
-/

open MeasureTheory ProbabilityTheory
open CSLibExt.MachineLearning.GeneralizationBounds

namespace ExpectedGeneralizationErrorTests

private noncomputable abbrev labels :=
  bernoulliMeasure true false ⟨(1 / 4 : ℝ), by constructor <;> norm_num⟩

private noncomputable abbrev coin :=
  bernoulliMeasure true false ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩

private def miss (h y : Bool) : ℝ := if h = y then 0 else 1

private theorem risk_miss (h : Bool) : risk miss labels h = if h then 3 / 4 else 1 / 4 := by
  rw [risk, integral_bernoulliMeasure]
  cases h <;> norm_num [miss, smul_eq_mul]

-- A learner that ignores its three examples and guesses a fair coin does not overfit.
example : expectedGeneralizationError miss labels (Kernel.const (Fin 3 → Bool) coin) = 0 :=
  expectedGeneralizationError_const Integrable.of_finite

/-- The learner that outputs its single example as its hypothesis. -/
private noncomputable def memorize : Kernel (Fin 1 → Bool) Bool :=
  Kernel.deterministic (fun s => s 0) (measurable_pi_apply 0)

private instance : IsMarkovKernel memorize := by
  unfold memorize
  infer_instance

private theorem sampleHypothesisLaw_memorize :
    sampleHypothesisLaw labels memorize =
      (Measure.pi fun _ : Fin 1 => labels).map (fun s => (s, s 0)) :=
  Measure.compProd_deterministic _

-- The memorizer's hypothesis has the law of the labels.
example : hypothesisLaw labels memorize = labels := by
  rw [hypothesisLaw, sampleHypothesisLaw_memorize, Measure.snd,
    Measure.map_map measurable_snd (by fun_prop)]
  exact (measurePreserving_eval (fun _ : Fin 1 => labels) 0).map_eq

private theorem empiricalRisk_memorize (s : Fin 1 → Bool) : empiricalRisk miss s (s 0) = 0 := by
  simp [empiricalRisk, miss, Fin.fin_one_eq_zero]

private theorem integral_comp_memorize (f : (Fin 1 → Bool) × Bool → ℝ) :
    ∫ p, f p ∂(sampleHypothesisLaw labels memorize) =
      ∫ s, f (s, s 0) ∂(Measure.pi fun _ : Fin 1 => labels) := by
  rw [sampleHypothesisLaw_memorize,
    integral_map (by fun_prop) (Integrable.of_finite (f := f)).aestronglyMeasurable]

private theorem integral_risk_memorize :
    ∫ p, risk miss labels p.2 ∂(sampleHypothesisLaw labels memorize) = 3 / 8 := by
  rw [integral_comp_memorize fun p => risk miss labels p.2,
    integral_comp_eval (μ := fun _ : Fin 1 => labels) (i := 0)
      (Integrable.of_finite (f := fun h => risk miss labels h)).aestronglyMeasurable,
    integral_bernoulliMeasure]
  norm_num [risk_miss, smul_eq_mul]

-- The memorizer fits its sample exactly.
example : ∫ p, empiricalRisk miss p.1 p.2 ∂(sampleHypothesisLaw labels memorize) = 0 := by
  simp [integral_comp_memorize, empiricalRisk_memorize]

-- Its expected generalization error is `3/8`.
example : expectedGeneralizationError miss labels memorize = 3 / 8 := by
  rw [expectedGeneralizationError, integral_comp_memorize fun p =>
    risk miss labels p.2 - empiricalRisk miss p.1 p.2]
  simp only [empiricalRisk_memorize, sub_zero]
  rw [← integral_risk_memorize, integral_comp_memorize fun p => risk miss labels p.2]

-- An independent hypothesis of the same law, on an independent example, also has expected
-- empirical risk `3/8`, as the ghost-sample identity says.
example : ∫ q, empiricalRisk miss q.1 q.2
    ∂((Measure.pi fun _ : Fin 1 => labels).prod (hypothesisLaw labels memorize)) = 3 / 8 := by
  rw [← integral_risk_eq_integral_empiricalRisk_prod memorize Integrable.of_finite,
    integral_risk_memorize]

-- The decomposition `E[L_μ(W)] = E[L_S(W)] + gen` and the ghost-sample difference for the
-- memorizer, whose hypotheses are integrable as every function on a finite space is.
example : expectedGeneralizationError miss labels memorize =
    ∫ q, empiricalRisk miss q.1 q.2
        ∂((Measure.pi fun _ : Fin 1 => labels).prod (hypothesisLaw labels memorize)) -
      ∫ p, empiricalRisk miss p.1 p.2 ∂(sampleHypothesisLaw labels memorize) :=
  expectedGeneralizationError_eq_sub memorize Integrable.of_finite fun _ => Integrable.of_finite

end ExpectedGeneralizationErrorTests
