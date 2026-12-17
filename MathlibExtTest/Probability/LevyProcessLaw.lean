/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LevyProcessLaw

/-! # Tests for `MathlibExt.Probability.LevyProcessLaw` -/

namespace MathlibExtTest.Probability.LevyProcessLaw

open MeasureTheory MathlibExt.Probability
open scoped NNReal

/-- The zero process started at `x` has, under a probability measure, the point mass at the
constant path `x` as its law. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (x : ℝ) :
    levyProcessLaw (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) P x = Measure.dirac (fun _ => x) := by
  simp [levyProcessLaw]

end MathlibExtTest.Probability.LevyProcessLaw
