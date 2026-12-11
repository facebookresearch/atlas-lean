/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GeneralizationBounds.BernsteinClass
public import CSLibExt.MachineLearning.PACLearning.BayesOptimal
public import CSLibExt.MachineLearning.PACLearning.RiskBridge

/-! # Tsybakov low noise implies the Bernstein condition for 0–1 loss -/

@[expose] public section

open MeasureTheory
open Cslib.MachineLearning.PACLearning

namespace CSLibExt.MachineLearning.GeneralizationBounds

/-- **Bernstein condition under a binary low-noise margin.** Let `D` be the joint law of a feature
and its binary label, and let `η(x)` be the conditional probability of label `true`. If the
feature marginal assigns mass at most `C t^α` to `|2η(x) - 1| ≤ t` for every `t > 0`, where
`α > 0`, then the class of measurable binary classifiers with 0–1 loss satisfies a Bernstein
condition with exponent `α / (α + 1)` relative to the Bayes threshold. A single `B > 0` works
for all classifiers. The chosen conditional version is `D.condKernel`; the existing Bayes
threshold sends ties to `false`.

Source: A. B. Tsybakov (2004), as reported in T. van Erven et al.,
*Fast Rates in Statistical and Online Learning*, arXiv:1507.02592v2, §5.1, footnote 6, for the
low-noise to Bernstein exponent correspondence. P. Massart and É. Nédélec, *Risk bounds
for statistical learning*, arXiv:math/0702683v1, §1.2.3, gives the weighted-disagreement
expression for 0–1 excess risk. -/
public theorem_wanted bernsteinClassCondition_zeroOneLoss_of_tsybakovMargin
    {X : Type*} [MeasurableSpace X] (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    (C α : ℝ) :
    let η := kernelTrueProb D.condKernel
    let H := {h : X → Bool // Measurable h}
    let hstar : H := ⟨binaryBayesClassifier η,
      measurable_binaryBayesClassifier (measurable_kernelTrueProb D.condKernel)⟩
    0 < α →
      (∀ t : ℝ, 0 < t → D.fst.real {x | |2 * (η x : ℝ) - 1| ≤ t} ≤ C * Real.rpow t α) →
      ∃ B, BernsteinClassCondition D (fun h : H => zeroOneLoss h.val) hstar B (α / (α + 1))

end CSLibExt.MachineLearning.GeneralizationBounds
