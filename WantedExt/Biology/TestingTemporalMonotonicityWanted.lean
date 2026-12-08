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

/-- Testing and temporal monotonicity bounds for cumulative infection.
The measurable events `C d`, `T d`, and `R d` describe infection, testing, and a positive
result by date `d`, with at most one test per person and `R d ⊆ T d`.
Perfect specificity is expressed as zero mass of false positives, so dates with no positive
tests are included. Conditional probabilities use `ProbabilityTheory.cond`, which gives zero
on a conditioning event of zero mass. The complement identity for the positivity rate is
therefore asserted only when the tested population has positive mass. The
`tested_upper_of_positiveResults` helper reuses the selective-testing prerequisite on its
positive-result domain.

At each date `d`, write `P` for `μ` and `π d = P(R d | T d)` for the positivity rate, and assume
that the infection rate among the tested negatives satisfies
`P(C d | T d ∩ (R d)ᶜ) ∈ [L₁₀ d, U₁₀ d]`, that testing monotonicity
`P(C d | (T d)ᶜ) ≤ P(C d | T d)` holds, and that infection is cumulative, `C d' ⊆ C d` for
`d' ≤ d`.
Testing monotonicity makes `[0, U₀ d]` a valid interval for infection among the untested,
where `U₀ d = π d + U₁₀ d * (1 - π d) = U₁₀ d + (1 - U₁₀ d) * π d`.
The displayed population endpoints `lower d` and `upper d` are valid bounds.

Dates range over an arbitrary linear order. Temporal refinement uses the supremum of earlier
lower bounds and the infimum of later upper bounds, as in the monotone instrumental-variable
bound. Their sets are nonempty because they include the current date and are bounded in the
required directions by the current infection probability. When extrema are attained, these
are exactly the displayed maximum and minimum. The refined interval is contained in the
original interval and has strictly smaller width (equivalently, is a proper subset) exactly
when an earlier lower bound is higher or a later upper bound is lower.

Sources: C. F. Manski and F. Molinari, "Estimating the COVID-19 infection rate: anatomy of an
inference problem", Journal of Econometrics 220(1) (2021), 181–192, Section 2.2,
Equations 8–13, https://doi.org/10.1016/j.jeconom.2020.04.041;
C. F. Manski and J. V. Pepper, "Monotone instrumental variables: with an application to the
returns to schooling", Econometrica 68(4) (2000), 997–1010, Proposition 1,
https://doi.org/10.1111/1468-0262.00144. -/
public theorem_wanted infectionRate_bounds_testing_temporalMonotonicity
    {Ω D : Type*} [MeasurableSpace Ω] [LinearOrder D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (C T R : D → Set Ω)
    (L₁₀ U₁₀ : D → ℝ)
    (hC : ∀ d, MeasurableSet (C d)) (hT : ∀ d, MeasurableSet (T d))
    (hR : ∀ d, MeasurableSet (R d)) (hRT : ∀ d, R d ⊆ T d)
    (hspec : ∀ d, μ.real (R d \ C d) = 0)
    (h₁₀ : ∀ d, μ[|T d ∩ (R d)ᶜ].real (C d) ∈ Icc (L₁₀ d) (U₁₀ d))
    (htesting : ∀ d, μ[|(T d)ᶜ].real (C d) ≤ μ[|T d].real (C d))
    (hcumulative : ∀ d' d, d' ≤ d → C d' ⊆ C d) :
    let π := fun d => μ[|T d].real (R d)
    let U₀ := fun d => π d + U₁₀ d * (1 - π d)
    let lower := fun d => μ.real (R d) + L₁₀ d * (1 - π d) * μ.real (T d)
    let upper := fun d => μ.real (R d) + U₁₀ d * (1 - π d) * μ.real (T d) +
      U₀ d * μ.real ((T d)ᶜ)
    (∀ d,
      μ.real (R d) = π d * μ.real (T d) ∧
      (0 < μ.real (T d) → μ[|T d].real ((R d)ᶜ) = 1 - π d) ∧
      U₀ d = U₁₀ d + (1 - U₁₀ d) * π d ∧
      μ[|T d].real (C d) ∈
        Icc (π d + L₁₀ d * (1 - π d)) (U₀ d) ∧
      μ[|(T d)ᶜ].real (C d) ∈ Icc 0 (U₀ d) ∧
      μ.real (C d) ∈ Icc (lower d) (upper d)) ∧
    Monotone (fun d => μ.real (C d)) ∧
    (∀ (bLower bUpper : D → ℝ),
      (∀ d, μ.real (C d) ∈ Icc (bLower d) (bUpper d)) → ∀ d,
      let past := bLower '' Iic d
      let future := bUpper '' Ici d
      let refinedLower := sSup past
      let refinedUpper := sInf future
      past.Nonempty ∧ BddAbove past ∧ future.Nonempty ∧ BddBelow future ∧
      μ.real (C d) ∈ Icc refinedLower refinedUpper ∧
      bLower d ≤ refinedLower ∧ refinedUpper ≤ bUpper d ∧
      Icc refinedLower refinedUpper ⊆ Icc (bLower d) (bUpper d) ∧
      (refinedUpper - refinedLower < bUpper d - bLower d ↔
        (∃ d' < d, bLower d < bLower d') ∨
        (∃ d' > d, bUpper d' < bUpper d)) ∧
      (Icc refinedLower refinedUpper ⊂ Icc (bLower d) (bUpper d) ↔
        (∃ d' < d, bLower d < bLower d') ∨
        (∃ d' > d, bUpper d' < bUpper d)) ∧
      (∀ l u, IsGreatest past l → IsLeast future u →
        refinedLower = l ∧ refinedUpper = u ∧ μ.real (C d) ∈ Icc l u))

end WantedExt.Biology.TestingTemporalMonotonicityWanted
