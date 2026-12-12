/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Classification.ConfusionCounts

/-!
# Tests for error and cost from confusion counts

* A sample of three records under the identity classifier on `Bool`: one false negative, one
  false positive and one true positive, so the error rate is `2 / 3` and the mean cost with
  false-positive cost `a` and false-negative cost `b` is `(a + b) / 3`.
* With the asymmetric costs `a = 1` and `b = 10` the mean cost on that sample is `11 / 3`.
* A repeated record is counted with its multiplicity.
-/

namespace CSLibExt.MachineLearning

open GeneralizationBounds (empiricalRisk)
open MathlibExt.Probability.Decision.BinaryCostAdapter (binaryCost)

/-- Records `(x, label)`; the classifier `id` decides `x`. -/
private def sample : Fin 3 → Bool × Bool := ![(false, true), (true, false), (true, true)]

example : confusionCount id sample false true = 1 := by decide
example : confusionCount id sample true false = 1 := by decide
example : confusionCount id sample true true = 1 := by decide
example : confusionCount id sample false false = 0 := by decide

example : confusionCount (n := 2) id ![(true, false), (true, false)] false true = 2 := by decide

example : empiricalRisk (fun f z =>
    (Cslib.MachineLearning.BayesClassifier.zeroOneLoss z.2 (f z.1)).toReal) sample id =
      2 / 3 := by
  rw [(empiricalRisk_eq_confusion_counts id sample 0 0 le_rfl le_rfl).1]
  have h₁ : confusionCount id sample false true = 1 := by decide
  have h₂ : confusionCount id sample true false = 1 := by decide
  rw [h₁, h₂]
  norm_num

example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    empiricalRisk (fun f z => binaryCost 0 b a 0 (f z.1) z.2) sample id = (a + b) / 3 := by
  rw [(empiricalRisk_eq_confusion_counts id sample a b ha hb).2]
  have h₁ : confusionCount id sample false true = 1 := by decide
  have h₂ : confusionCount id sample true false = 1 := by decide
  rw [h₁, h₂]
  norm_num

example :
    empiricalRisk (fun f z => binaryCost 0 10 1 0 (f z.1) z.2) sample id = 11 / 3 := by
  rw [(empiricalRisk_eq_confusion_counts id sample 1 10 zero_le_one (by norm_num)).2]
  have h₁ : confusionCount id sample false true = 1 := by decide
  have h₂ : confusionCount id sample true false = 1 := by decide
  rw [h₁, h₂]
  norm_num

end CSLibExt.MachineLearning
