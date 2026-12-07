/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GeneralizationBounds.ApproximationEstimation

open MeasureTheory Set

namespace CSLibExt.MachineLearning.GeneralizationBounds

/-- **Approximation–estimation decomposition.** The approximation error is the
sample-independent infimum of the population risks in a nonempty hypothesis class. For every
sample, an in-class learner's estimation error is its risk minus this infimum, is nonnegative,
and sums with the approximation error to give its risk. An in-class hypothesis attains the
infimum exactly when it minimizes risk; attainment is not assumed.

The hypothesis `hb` ensures that the real-valued infimum is a greatest lower bound. It holds,
in particular, for nonnegative integrable losses. As with `risk`, interpreting the real integral
as an ordinary finite expectation requires integrability of the losses.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press (2014), Section 5.2. -/
public theorem_wanted approximation_estimation_decomposition {F Z Sample : Type*}
    [MeasurableSpace Z] (L : F → Z → ℝ) (ν : Measure Z) [IsProbabilityMeasure ν]
    (H : Set F) (hH : H.Nonempty) (hb : BddBelow (risk L ν '' H)) (learn : Sample → H) :
    IsGLB (risk L ν '' H) (approximationError L ν H) ∧
      (∀ s : Sample,
        estimationError L ν (learn s) = risk L ν (learn s) - approximationError L ν H ∧
          0 ≤ estimationError L ν (learn s) ∧
          risk L ν (learn s) = approximationError L ν H + estimationError L ν (learn s)) ∧
      (∀ f ∈ H, approximationError L ν H = risk L ν f ↔ IsMinOn (risk L ν) H f)

end CSLibExt.MachineLearning.GeneralizationBounds
