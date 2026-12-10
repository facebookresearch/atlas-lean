/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BayesianMissingInformation

open MeasureTheory
open WantedExt.Biology.BayesianMissingInformationWanted

variable {Ω A S : Type} [MeasurableSpace Ω] [Fintype A] [Fintype S]

-- Under the zero measure the expected missing information vanishes.
example (Θ : Ω → A → S → PMF S) (Φ : A → S → PMF S) :
    expectedMissingInformation (0 : Measure Ω) Θ Φ = 0 := by
  simp [expectedMissingInformation]

-- Under the zero measure the predictive next-state law is the zero measure.
example [MeasurableSpace S] (Θ : Ω → A → S → PMF S) (a : A) (s : S) :
    predictiveNextState (0 : Measure Ω) Θ a s = 0 := by
  simp [predictiveNextState]
