/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Probability.Distributions.Erlang

open MeasureTheory ProbabilityTheory

-- Two independent rate-2 exponentials sum to a gamma law of shape 2 and rate 2,
-- not to a gamma law of scale 2 or to the exponential law with doubled rate.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Fin 2 → Ω → ℝ}
    (hind : iIndepFun X μ) (h : ∀ i, HasLaw (X i) (expMeasure 2) μ) :
    HasLaw (fun ω ↦ X 0 ω + X 1 ω) (gammaMeasure 2 2) μ := by
  simpa [Fin.sum_univ_two] using hind.hasLaw_sum_expMeasure (by norm_num) h
