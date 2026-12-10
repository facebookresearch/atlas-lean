/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Generative.BayesClassifier
public import CSLibExt.MachineLearning.PACLearning.RiskBridge
public import MathlibExt.Probability.Decision.BinaryCostAdapter

@[expose] public section

namespace CSLibExt.MachineLearning

open GeneralizationBounds (empiricalRisk)
open MathlibExt.Probability.Decision.BinaryCostAdapter (binaryCost)

/-- Number of sample records with true label `i` and decision `j` (`false = 0`, `true = 1`).
Counting indices preserves the multiplicity of repeated records. -/
def confusionCount {X : Type*} {n : ℕ} (h : X → Bool) (S : Fin n → X × Bool)
    (i j : Bool) : ℕ :=
  (Finset.univ.filter fun k => (S k).2 = i ∧ h (S k).1 = j).card

/-- **Sample error and mean decision loss from confusion counts.** For an arbitrary binary
classifier and a nonempty labelled sample, the error rate is `(N₀₁ + N₁₀) / n` and the mean
sample loss is `(a * N₀₁ + b * N₁₀) / n`, where `a ≥ 0` is the false-positive cost and
`b ≥ 0` is the false-negative cost. Correct decisions cost zero. Labels use `false = 0`
and `true = 1`; the counts index truth first and decision second. The Bayes classifier's
zero-one loss is converted to `ℝ` by `toReal`, since its values are zero and one.

Sources: Phil Chodrow, *Decision Theory in Classification*, “Cost in Decision Making,”
definitions 8.1–8.3,
https://www.philchodrow.prof/ml-notes-update/chapters/12-decision-theory.html#cost-in-decision-making;
Moritz Hardt and Benjamin Recht, *Patterns, Predictions, and Actions* (2022),
“Generalization gap,” https://mlstory.org/generalization.html#generalization-gap. -/
public theorem_wanted empiricalRisk_eq_confusion_counts {X : Type*} {n : ℕ} [NeZero n]
    (h : X → Bool) (S : Fin n → X × Bool) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    empiricalRisk (fun f z =>
      (Cslib.MachineLearning.BayesClassifier.zeroOneLoss z.2 (f z.1)).toReal) S h =
        ((confusionCount h S false true : ℝ) + (confusionCount h S true false : ℝ)) /
          (n : ℝ) ∧
    empiricalRisk (fun f z => binaryCost 0 b a 0 (f z.1) z.2) S h =
      (a * (confusionCount h S false true : ℝ) +
        b * (confusionCount h S true false : ℝ)) / (n : ℝ)

end CSLibExt.MachineLearning
