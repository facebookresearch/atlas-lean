/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Generative.BayesClassifier
public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import MathlibExt.Probability.Decision.BinaryCostAdapter

/-!
# Error and cost from confusion counts

For a binary classifier `h` and a labelled sample `S` of size `n`, `confusionCount h S i j`
counts the sample records with true label `i` and decision `j`. For a nonempty sample
(`n > 0`), the sample error rate is `(N₀₁ + N₁₀) / n`, and for nonnegative costs `a` and `b`
the mean sample loss under the cost that charges `a` for a false positive, `b` for a false
negative and nothing for a correct decision is `(a * N₀₁ + b * N₁₀) / n`
(`empiricalRisk_eq_confusion_counts`).
-/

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
The hypotheses `_ha` and `_hb` preserve the wanted statement's nonnegative-cost convention;
the proof does not use them.

Sources: Phil Chodrow, *Decision Theory in Classification*, section “Cost in Decision Making,”
definitions 8.1–8.3 (cost matrix, confusion matrix, and expected cost as the sum of their
entrywise products divided by the number of examples),
https://www.philchodrow.prof/ml-notes-update/chapters/12-decision-theory.html;
Moritz Hardt and Benjamin Recht, *Patterns, Predictions, and Actions* (2022),
“Generalization gap” (empirical risk as the sample average of a per-example loss),
https://mlstory.org/generalization.html#generalization-gap. The two count formulas, as the
cases of the cost matrices with zero diagonal and off-diagonal entries `1, 1` and `a, b`, and
their identification with the empirical risk are derived here. -/
theorem empiricalRisk_eq_confusion_counts {X : Type*} {n : ℕ} [NeZero n]
    (h : X → Bool) (S : Fin n → X × Bool) (a b : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    empiricalRisk (fun f z =>
      (Cslib.MachineLearning.BayesClassifier.zeroOneLoss z.2 (f z.1)).toReal) S h =
        ((confusionCount h S false true : ℝ) + (confusionCount h S true false : ℝ)) /
          (n : ℝ) ∧
    empiricalRisk (fun f z => binaryCost 0 b a 0 (f z.1) z.2) S h =
      (a * (confusionCount h S false true : ℝ) +
        b * (confusionCount h S true false : ℝ)) / (n : ℝ) := by
  have hcount (i j : Bool) : (confusionCount h S i j : ℝ) =
      ∑ k, if (S k).2 = i ∧ h (S k).1 = j then (1 : ℝ) else 0 := by
    simp [confusionCount, Finset.sum_boole]
  refine ⟨?_, ?_⟩
  · rw [empiricalRisk, one_div_mul_eq_div, hcount, hcount, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    cases (S k).2 <;> cases h (S k).1 <;>
      simp [Cslib.MachineLearning.BayesClassifier.zeroOneLoss_apply]
  · rw [empiricalRisk, one_div_mul_eq_div, hcount, hcount, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    cases (S k).2 <;> cases h (S k).1 <;> simp [binaryCost]

end CSLibExt.MachineLearning
