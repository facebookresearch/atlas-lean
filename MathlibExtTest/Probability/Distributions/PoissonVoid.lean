/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.PoissonVoid

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

-- Only coordinate zero is constrained: the other rate does not enter the exponent.
example (r : Fin 2 → ℝ≥0) :
    (Measure.pi fun i => poissonMeasure (r i)) {k | k 0 = 0} =
      ENNReal.ofReal (Real.exp (-(r 0 : ℝ))) := by
  simpa using pi_poissonMeasure_zero_on r ({0} : Finset (Fin 2))

-- Zero intensity on the queried coordinates gives a sure event.
example : (Measure.pi fun _ : Fin 2 => poissonMeasure 0) {k | ∀ i, k i = 0} = 1 := by
  simpa using pi_poissonMeasure_zero_on (fun _ : Fin 2 => 0) Finset.univ
