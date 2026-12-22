/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovWindowAgreement

/-! # Boundary cases for agreement windows -/

open MeasureTheory
open MathlibExt.Probability.MarkovWordCollision

namespace MathlibExtTest.Probability.MarkovWindowAgreement

private def X (j : ℕ) (_ : Unit) : Fin 2 := if j = 3 then 1 else 0

private def Y (_ : ℕ) (_ : Unit) : Fin 2 := 0

-- A vacant window still agrees, even when the corresponding first letters differ.
example (μ ν : Measure Unit) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    windowAgreementProbability (M := 1) μ ν X Y 3 7 0 = 1 :=
  windowAgreementProbability_zero μ ν X Y 3 7

-- A one-letter window examines the starting times, not the following times.
example (μ ν : Measure Unit) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    windowAgreementProbability (M := 1) μ ν X Y 2 7 1 = 1 ∧
      windowAgreementProbability (M := 1) μ ν X Y 3 7 1 = 0 := by
  constructor
  · rw [windowAgreementProbability_one]
    simp [X, Y, measureReal_def]
  · rw [windowAgreementProbability_one]
    have h : (1 : Fin 2) ≠ 0 := by decide
    simp [X, Y, h, measureReal_def]

end MathlibExtTest.Probability.MarkovWindowAgreement
