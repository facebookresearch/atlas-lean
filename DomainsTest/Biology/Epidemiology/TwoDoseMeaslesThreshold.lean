/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.TwoDoseMeaslesThreshold

namespace TwoDoseMeaslesThresholdTest

open WantedExt.Biology.TwoDoseMeaslesThresholdWanted

/-- The denominator `D` of the disease-free state. -/
example (P : Params) : P.D = (P.η + P.μ) * (P.ρ + P.σ + P.μ) - P.ρ * P.η :=
  rfl

/-- The feasible region is the nonnegative part below the population size. -/
example (P : Params) (x : State) :
    x ∈ P.feasible ↔ (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 + x 4 ≤ P.N :=
  Iff.rfl

/-- The disease-free state has no exposed and no infectious individuals. -/
example (P : Params) : P.diseaseFree 3 = 0 ∧ P.diseaseFree 4 = 0 := by
  simp [Params.diseaseFree]

end TwoDoseMeaslesThresholdTest
