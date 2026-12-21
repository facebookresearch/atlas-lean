/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.HierarchicalPoissonContacts
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Topology.UnitInterval

/-!
# Poisson random-effects model of age- and location-specific contact rates

In a contact survey, let `X^L_{i,α}` be the number of contacts that participant `i`, of age
group `a_i`, reports at location `L ∈ {home, work, school, other}` with individuals of age group
`α`. Prem et al. (2021) model these counts as

  `X^L_{i,α} ~ Po(σ_i λ^L_{a_i,α})`,

independently given the parameters, where `σ_i > 0` is a random effect for the overall social
activity of participant `i`, shared by all its locations, and `λ^L_{a,α}` is the daily contact
rate between age groups `a` and `α` at location `L`. The rates get a hierarchical prior that
makes successive age groups share hyperparameters. The location-specific matrices
`C^L = (λ^L_{a,α})` add up to the all-locations matrix `C = C^H + C^W + C^S + C^O`; a
physical-distancing intervention that reduces transmission outside the household by a fraction
`f ∈ [0, 1]` replaces `C` by `C^H + (1 - f) (C^W + C^S + C^O)` in an age-structured transmission
model, whose next-generation matrix is proportional to the contact matrix times the age-specific
susceptibility and infectiousness, and whose basic reproduction number is that matrix's spectral
radius.

## Main definitions

* `ContactSurveyModel`: the participants' age groups, their activity effects `σ_i > 0` and the
  location-specific rates `λ^L_{a,α} ≥ 0`.
* `ContactSurveyModel.mean`, `ContactSurveyModel.law`: the Poisson means `σ_i λ^L_{a_i,α}` and
  the law of independent counts `X^L_{i,α} ~ Po(σ_i λ^L_{a_i,α})`.
* `smoothRates`: the smoothness link of the rates' prior on an age grid,
  `log λ^L_c = (∑_{d ∈ N(c)} ε^L_d) / |N(c)|`.
* `ContactSurveyModel.contactMatrix`, `allLocationsContactMatrix`, `distancedContactMatrix`: the
  matrices `C^L`, `C = C^H + C^W + C^S + C^O` and `C^H + (1 - f) (C^W + C^S + C^O)`.
* `nextGenerationMatrix`, `basicReproductionNumber`: `K = q diag(u) C diag(y)` and `R₀ = ρ(K)`.

## Main results

* `ContactSurveyModel.hasLaw_law`, `ContactSurveyModel.iIndepFun_law`: under the law, each count
  is Poisson with its mean, and the counts are independent.

## References

* K. Prem, K. van Zandvoort, P. Klepac, R. M. Eggo, N. G. Davies, CMMID COVID-19 Working Group,
  A. R. Cook and M. Jit, "Projecting contact matrices in 177 geographical regions: an update and
  comparison with empirical data for the COVID-19 era", PLoS Computational Biology 17(7) (2021),
  e1009098, Materials and methods, "Updating country-specific demography and setting
  parameters" and "Impact on modelling of interventions", and S1 Text, sections A.7 and A.8.
  https://doi.org/10.1371/journal.pcbi.1009098.
* K. Prem, A. R. Cook and M. Jit, "Projecting social contact matrices in 152 countries using
  contact surveys and demographic data", PLoS Computational Biology 13(9) (2017), e1005697,
  Fig 5. https://doi.org/10.1371/journal.pcbi.1005697.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.SyntheticContactMatrices

open MeasureTheory ProbabilityTheory Matrix
open WantedExt.Biology.HierarchicalPoissonContactsWanted
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)
open scoped NNReal

variable {ι A : Type*}

/-- **Parameters of the Poisson random-effects contact model** for participants `ι` and age
groups `A`: each participant `i` has an age group `a_i` and a social-activity random effect
`σ_i > 0`, one value shared by all of `i`'s locations, and each location `L` has daily contact
rates `λ^L_{a,α} ≥ 0` between age groups `a` and `α`.

Source: K. Prem et al., "Projecting contact matrices in 177 geographical regions: an update and
comparison with empirical data for the COVID-19 era", PLoS Computational Biology 17(7) (2021),
e1009098, Materials and methods, "Updating country-specific demography and setting parameters".
https://doi.org/10.1371/journal.pcbi.1009098. -/
structure ContactSurveyModel (ι A : Type*) where
  /-- The age group `a_i` of participant `i`. -/
  age : ι → A
  /-- The social-activity random effect `σ_i` of participant `i`. -/
  activity : ι → ℝ≥0
  /-- Every activity effect is positive: `σ_i > 0`. -/
  activity_pos : ∀ i, 0 < activity i
  /-- The daily contact rate `λ^L_{a,α}` between age groups `a` and `α` at location `L`. -/
  rate : ContactLocation → Matrix A A ℝ≥0

namespace ContactSurveyModel

/-- **Poisson mean of a survey count**: `μ^L_{i,α} = σ_i λ^L_{a_i,α}` for the contacts that
participant `i` reports at location `L` with individuals of age group `α`, indexed by
`(i, α, L)`.

Source: K. Prem et al., PLoS Computational Biology 17(7) (2021), e1009098, Materials and methods,
"Updating country-specific demography and setting parameters".
https://doi.org/10.1371/journal.pcbi.1009098. -/
def mean (m : ContactSurveyModel ι A) (j : ι × A × ContactLocation) : ℝ≥0 :=
  m.activity j.1 * m.rate j.2.2 (m.age j.1) j.2.1

/-- **Poisson random-effects law of contact-survey counts.** For finitely many participants and
age groups, the law on count vectors `X = (X^L_{i,α})`, indexed by `(i, α, L)`, under which the
counts are independent and `X^L_{i,α} ~ Po(σ_i λ^L_{a_i,α})`: the product of these Poisson laws.
It is the law of the counts given the parameters `a`, `σ` and `λ`.

Source: K. Prem et al., "Projecting contact matrices in 177 geographical regions: an update and
comparison with empirical data for the COVID-19 era", PLoS Computational Biology 17(7) (2021),
e1009098, Materials and methods, "Updating country-specific demography and setting parameters".
https://doi.org/10.1371/journal.pcbi.1009098. -/
noncomputable def law [Fintype ι] [Fintype A] (m : ContactSurveyModel ι A) :
    Measure (ι × A × ContactLocation → ℕ) :=
  Measure.pi fun j => poissonMeasure (m.mean j)

instance instIsProbabilityMeasureLaw [Fintype ι] [Fintype A] (m : ContactSurveyModel ι A) :
    IsProbabilityMeasure m.law := by
  unfold law
  infer_instance

/-- Under `ContactSurveyModel.law`, the count `X^L_{i,α}` has the Poisson law with mean
`σ_i λ^L_{a_i,α}`.

Source: K. Prem et al., PLoS Computational Biology 17(7) (2021), e1009098, Materials and methods,
"Updating country-specific demography and setting parameters".
https://doi.org/10.1371/journal.pcbi.1009098. -/
theorem hasLaw_law [Fintype ι] [Fintype A] (m : ContactSurveyModel ι A)
    (j : ι × A × ContactLocation) :
    HasLaw (fun x => x j) (poissonMeasure (m.mean j)) m.law :=
  (measurePreserving_eval (fun j => poissonMeasure (m.mean j)) j).hasLaw

/-- Under `ContactSurveyModel.law`, the counts `X^L_{i,α}` are independent.

Source: K. Prem et al., PLoS Computational Biology 17(7) (2021), e1009098, Materials and methods,
"Updating country-specific demography and setting parameters".
https://doi.org/10.1371/journal.pcbi.1009098. -/
theorem iIndepFun_law [Fintype ι] [Fintype A] (m : ContactSurveyModel ι A) :
    iIndepFun (fun j (x : ι × A × ContactLocation → ℕ) => x j) m.law :=
  iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

/-- **Location-specific contact matrix** `C^L = (λ^L_{a,α})_{a,α}` of the model, with real
entries.

Source: K. Prem et al., PLoS Computational Biology 17(7) (2021), e1009098, Materials and methods,
"Updating country-specific demography and setting parameters".
https://doi.org/10.1371/journal.pcbi.1009098. -/
def contactMatrix (m : ContactSurveyModel ι A) (L : ContactLocation) : Matrix A A ℝ :=
  (m.rate L).map ((↑) : ℝ≥0 → ℝ)

end ContactSurveyModel

/-- **Smoothness link of the contact-rate prior.** On a grid of `K` age groups, for
hyperparameters `ε^L_d ∈ ℝ` (`L` a location, `d` a cell of `Fin K × Fin K`), the rates
`λ^L_c = exp((∑_{d ∈ N(c)} ε^L_d) / |N(c)|)`, so that
`log λ^L_c = (∑_{d ∈ N(c)} ε^L_d) / |N(c)|`, where `N(c)` (`ageCellNeighborhood`) is the cell
`c = (a, α)` together with its up to four orthogonally adjacent cells. Adjacent cells share
hyperparameters; a prior on the hyperparameters becomes, through this map, the prior of the rates.
`Fin K` relabels the age groups `1, …, K`.

Source: K. Prem et al., "Projecting contact matrices in 177 geographical regions: an update and
comparison with empirical data for the COVID-19 era", PLoS Computational Biology 17(7) (2021),
e1009098, S1 Text, section A.8, "Prior distribution of parameters".
https://doi.org/10.1371/journal.pcbi.1009098. -/
noncomputable def smoothRates {K : ℕ} (ε : ContactLocation → Fin K × Fin K → ℝ) :
    ContactLocation → Matrix (Fin K) (Fin K) ℝ≥0 :=
  fun L a α => ⟨Real.exp ((∑ d ∈ ageCellNeighborhood (a, α), ε L d) /
      (ageCellNeighborhood (a, α)).card), (Real.exp_pos _).le⟩

@[simp]
theorem coe_smoothRates {K : ℕ} (ε : ContactLocation → Fin K × Fin K → ℝ) (L : ContactLocation)
    (a α : Fin K) :
    (smoothRates ε L a α : ℝ) =
      Real.exp ((∑ d ∈ ageCellNeighborhood (a, α), ε L d) / (ageCellNeighborhood (a, α)).card) :=
  rfl

/-- **All-locations contact matrix** `C = C^H + C^W + C^S + C^O`, the sum of the
location-specific matrices at home, work, school and other locations.

Source: K. Prem, A. R. Cook and M. Jit, "Projecting social contact matrices in 152 countries
using contact surveys and demographic data", PLoS Computational Biology 13(9) (2017), e1005697,
Fig 5 ("the sum across the four locations").
https://doi.org/10.1371/journal.pcbi.1005697. -/
def allLocationsContactMatrix (C : ContactLocation → Matrix A A ℝ) : Matrix A A ℝ :=
  C .home + C .work + C .school + C .other

/-- **Contact matrix under physical distancing.** A physical-distancing intervention that reduces
transmission outside the household by a fraction `f ∈ [0, 1]` replaces the all-locations matrix
by `C^H + (1 - f) (C^W + C^S + C^O)`: home contacts are kept and contacts at work, school and
other locations are scaled by `1 - f`.

Source: K. Prem et al., "Projecting contact matrices in 177 geographical regions: an update and
comparison with empirical data for the COVID-19 era", PLoS Computational Biology 17(7) (2021),
e1009098, Materials and methods, "Impact on modelling of interventions".
https://doi.org/10.1371/journal.pcbi.1009098. -/
def distancedContactMatrix (f : unitInterval) (C : ContactLocation → Matrix A A ℝ) :
    Matrix A A ℝ :=
  C .home + (1 - (f : ℝ)) • (C .work + C .school + C .other)

/-- **Next-generation matrix of an age-structured transmission model** with contact matrix `C`:
`K = q diag(u) C diag(y)`, with entries `K_{a,α} = q u_a C_{a,α} y_α`, for a constant `q`, the
susceptibility `u_a` of age group `a` and the infectiousness `y_α` of age group `α`. It is
proportional, with factor `q`, to the contact matrix times the age-specific susceptibility and
infectiousness.

Source: K. Prem et al., "Projecting contact matrices in 177 geographical regions: an update and
comparison with empirical data for the COVID-19 era", PLoS Computational Biology 17(7) (2021),
e1009098, Materials and methods, "Impact on modelling of interventions", Fig 4 and S1 Text,
section A.7. https://doi.org/10.1371/journal.pcbi.1009098. -/
def nextGenerationMatrix [Fintype A] [DecidableEq A] (q : ℝ) (u y : A → ℝ) (C : Matrix A A ℝ) :
    Matrix A A ℝ :=
  q • (diagonal u * C * diagonal y)

/-- **Basic reproduction number of the age-structured transmission model**: `R₀ = ρ(K)`, the
spectral radius (largest modulus of a complex eigenvalue) of the next-generation matrix
`K = q diag(u) C diag(y)` (`nextGenerationMatrix`), written as `R0 K 1`, the basic reproduction
number `ρ(F V⁻¹)` with `F = K` and `V = 1`. The source computes `R₀` as the absolute value of
the dominant eigenvalue of the next-generation matrix of its age-stratified model.

Source: K. Prem et al., "Projecting contact matrices in 177 geographical regions: an update and
comparison with empirical data for the COVID-19 era", PLoS Computational Biology 17(7) (2021),
e1009098, S1 Text, section A.7. https://doi.org/10.1371/journal.pcbi.1009098. -/
noncomputable def basicReproductionNumber [Fintype A] [DecidableEq A] (q : ℝ) (u y : A → ℝ)
    (C : Matrix A A ℝ) : ℝ :=
  R0 (nextGenerationMatrix q u y C) 1

end Domains.Biology.Epidemiology.SyntheticContactMatrices
