/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.HierarchicalPoissonContacts
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Poisson random-effects model of age- and location-specific contact rates

In a contact survey, participant `i` of age group `a i` reports `X^L_{i,α}` contacts at location
`L` (home, work, school or other) with individuals of age group `α`. Given the parameters, the
counts are independent with

`X^L_{i,α} ~ Poisson (σ_i λ^L_{a i, α})`,

where `σ_i > 0` is the participant-level random effect for overall social activity, shared across
that participant's locations, and `λ^L_{a, α}` is the daily contact rate between age groups `a`
and `α` at location `L`. The location-specific matrices `C^L = (λ^L_{a,α})` add up to the
all-locations matrix `C`, and a physical-distancing intervention that reduces transmission outside
the household by a fraction `f ∈ [0, 1]` replaces `C` by `C^home + (1 - f) (C^work + C^school +
C^other)`. In an age-structured transmission model, the next-generation matrix is proportional to
the contact matrix times the age-specific susceptibility and infectiousness.

This file defines the conditional law of the counts, the matrices and the next-generation matrix
for a given parameter set. The smoothness prior of the rates across successive age groups and the
projection to countries without surveys, which the source describes only in words, are not
defined here.

Source: K. Prem et al., "Projecting contact matrices in 177 geographical regions: an update and
comparison with empirical data for the COVID-19 era", PLoS Computational Biology 17(7) (2021),
e1009098, Materials and methods, "Updating country-specific demography and setting parameters" and
"Impact on modelling of interventions", <https://doi.org/10.1371/journal.pcbi.1009098>.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.PoissonRandomEffectsContactRates

open MeasureTheory ProbabilityTheory
open scoped NNReal
open WantedExt.Biology.HierarchicalPoissonContactsWanted (ContactLocation)

variable {K : ℕ} {ι : Type*}

/-- The daily contact rates `λ^L_{a, α}` between age groups `a` and `α` at each location `L`, for
`K` age groups. -/
abbrev ContactRates (K : ℕ) : Type := ContactLocation → Fin K → Fin K → ℝ≥0

/-- The Poisson mean `σ_i λ^L_{a_i, α}` of the number of contacts that participant `i` of age
group `a i` reports at location `L` with age group `α`, for the social-activity effect `σ`. -/
def contactMean (a : ι → Fin K) (σ : ι → ℝ≥0) (rates : ContactRates K)
    (x : ι × ContactLocation × Fin K) : ℝ≥0 :=
  σ x.1 * rates x.2.1 (a x.1) x.2.2

/-- The law of the survey contact counts `X^L_{i,α}`, indexed by participant, location and age
group of the contacted individuals, given the parameters: independent Poisson variables with means
`σ_i λ^L_{a_i, α}` (`contactMean`). -/
noncomputable def contactCountLaw [Fintype ι] (a : ι → Fin K) (σ : ι → ℝ≥0)
    (rates : ContactRates K) : Measure (ι × ContactLocation × Fin K → ℕ) :=
  Measure.pi fun x => poissonMeasure (contactMean a σ rates x)

/-- The location-specific contact matrix `C^L = (λ^L_{a, α})`. -/
def locationMatrix (rates : ContactRates K) (L : ContactLocation) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun a α => (rates L a α : ℝ)

/-- The all-locations contact matrix `C = C^home + C^work + C^school + C^other`. -/
def allLocationsMatrix (rates : ContactRates K) : Matrix (Fin K) (Fin K) ℝ :=
  locationMatrix rates .home + locationMatrix rates .work + locationMatrix rates .school +
    locationMatrix rates .other

/-- The contact matrix `C^home + (1 - f) (C^work + C^school + C^other)` under a physical-distancing
intervention that reduces transmission outside the household by the fraction `f`. -/
def distancingMatrix (rates : ContactRates K) (f : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  locationMatrix rates .home +
    (1 - f) • (locationMatrix rates .work + locationMatrix rates .school +
      locationMatrix rates .other)

/-- The next-generation matrix `q · diag(s) C diag(i)` of an age-structured transmission model
with contact matrix `C`, age-specific susceptibility `s`, age-specific infectiousness `i` and an
overall transmission constant `q`: the entry `(a, α)` is `q s_a C_{a α} i_α`, the new infections
in age group `a` from one infective of age group `α`. -/
def nextGenerationMatrix (q : ℝ) (s i : Fin K → ℝ) (C : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  q • (Matrix.diagonal s * C * Matrix.diagonal i)

/-- With no distancing the distancing matrix is the all-locations matrix. -/
theorem distancingMatrix_zero (rates : ContactRates K) :
    distancingMatrix rates 0 = allLocationsMatrix rates := by
  simp [distancingMatrix, allLocationsMatrix, add_assoc]

/-- Full distancing outside the household leaves only the household matrix. -/
theorem distancingMatrix_one (rates : ContactRates K) :
    distancingMatrix rates 1 = locationMatrix rates .home := by
  simp [distancingMatrix]

/-- The entry `(a, α)` of the next-generation matrix is `q s_a C_{a α} i_α`. -/
theorem nextGenerationMatrix_apply (q : ℝ) (s i : Fin K → ℝ) (C : Matrix (Fin K) (Fin K) ℝ)
    (a α : Fin K) : nextGenerationMatrix q s i C a α = q * (s a * C a α * i α) := by
  simp [nextGenerationMatrix, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]

/-- The count law is a probability measure. -/
instance [Fintype ι] (a : ι → Fin K) (σ : ι → ℝ≥0) (rates : ContactRates K) :
    IsProbabilityMeasure (contactCountLaw a σ rates) := by
  unfold contactCountLaw
  infer_instance

end Domains.Biology.Epidemiology.PoissonRandomEffectsContactRates
