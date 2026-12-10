/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.SuccessiveElimination.Guarantee
import all CSLibExtTest.MachineLearning.Bandit.CanonicalModelBernoulliTests

/-!
# Fixed-confidence selection in a Bernoulli A/B experiment

The second treatment has a higher conversion probability. The cutoff is expressed directly
in terms of the difference between conversion probabilities.
-/

open MeasureTheory ProbabilityTheory unitInterval Finset
open Cslib.MachineLearning Cslib.MachineLearning.Bandit
open Cslib.MachineLearning.SuccessiveElimination
open CSLibExtTest.MachineLearning.Bandit.Bernoulli

namespace CSLibExtTest.MachineLearning.SuccessiveElimination

example (p : Fin 2 → I) (hp : (p 0 : ℝ) < p 1) :
    let B := 2 * gapCutoff ((p 1 : ℝ) - p 0) 2 (1 / 20)
    let r := radius 2 (1 / 20)
    19 / 20 ≤ (canonicalLaw (bernoulliBandit p) (sePolicy r) B).real
      {h | seStopped r h ∧ seArm r h = 1 ∧ seSamples r h ≤ B} := by
  have hmean (i : Fin 2) : (bernoulliBandit p).mean i = p i := by
    change ∫ y, y ∂bernoulliMeasure (1 : ℝ) 0 (p i) = _
    rw [integral_bernoulliMeasure]
    simp
  have hsupport (i : Fin 2) : ∀ᵐ y ∂(bernoulliBandit p).law i, y ∈ Set.Icc (0 : ℝ) 1 := by
    change ∀ᵐ y ∂bernoulliMeasure (1 : ℝ) 0 (p i), y ∈ Set.Icc (0 : ℝ) 1
    rw [ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Icc.compl (by simp) (by simp)
  have hstrict : (bernoulliBandit p).mean 0 < (bernoulliBandit p).mean 1 := by
    simpa only [hmean] using hp
  have hbest (i : Fin 2) (hi : i ≠ 1) :
      (bernoulliBandit p).mean i < (bernoulliBandit p).mean 1 := by
    fin_cases i
    · exact hstrict
    · exact False.elim (hi rfl)
  have he : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  let B := 2 * gapCutoff ((p 1 : ℝ) - p 0) 2 (1 / 20)
  have h := one_sub_le_measureReal_stopped_best (bernoulliBandit p) (δ := 1 / 20)
    (by norm_num) (by norm_num) hsupport 1 hbest B (by simp [B, he, hmean])
  simpa only [he, sum_singleton, hmean, show 1 - (1 / 20 : ℝ) = 19 / 20 by norm_num] using h

end CSLibExtTest.MachineLearning.SuccessiveElimination
