/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SelectiveTestingInfectionBounds
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Domains.Biology.TestingTemporalMonotonicity

@[expose] public section

namespace WantedExt.Biology.TestingTemporalMonotonicityWanted

open MeasureTheory ProbabilityTheory Set

private theorem tested_upper_of_positiveResults
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {C T R : Set Ω} (hC : MeasurableSet C) (hT : MeasurableSet T)
    (hR : MeasurableSet R) (hRT : R ⊆ T) (L₁₀ U₁₀ : ℝ)
    (hspec : μ[|R].real C = 1) (h₁₀ : μ[|T ∩ Rᶜ].real C ∈ Icc L₁₀ U₁₀) :
    μ[|T].real C ≤ μ[|T].real R + U₁₀ * μ[|T].real Rᶜ := by
  have h := Domains.Biology.Epidemiology.SelectiveTestingInfectionBounds.infectionRate_bounds
    μ hC hT hR hRT (μ[|Tᶜ].real C) (μ[|Tᶜ].real C) L₁₀ U₁₀
  exact ((h.2 hspec ⟨le_rfl, le_rfl⟩ h₁₀).2.2.1).1.2

end WantedExt.Biology.TestingTemporalMonotonicityWanted
