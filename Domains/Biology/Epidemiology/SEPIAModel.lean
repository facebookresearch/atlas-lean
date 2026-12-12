/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Ring

/-!
# The SEPIA compartmental model

A closed community with compartments of susceptible (`S`), exposed (`E`),
presymptomatic infectious (`P`), severely symptomatic infectious (`I`),
asymptomatic or mildly symptomatic infectious (`A`), hospitalized (`H`),
home-quarantined (`Q`), recovered (`R`) and dead (`D`) individuals. All rates
are nonnegative constants, `σ ∈ [0,1]` is the probability that a
presymptomatic individual develops severe symptoms, and `ζ ∈ [0,1]` is the
fraction of isolated symptomatic individuals who are quarantined at home
rather than hospitalized. With the frequency-dependent force of infection

  `λ = (βP P + βI I + βA A) / (S + E + P + I + A + R)`

(`forceOfInfection`, taken to be `0` when the mixing population
`S + E + P + I + A + R` is `0`; isolated and dead individuals do not transmit and
are excluded from the mixing denominator), the SEPIA model (`sepiaModel`) is

  `Ṡ = -λS`, `Ė = λS - δE E`, `Ṗ = δE E - δP P`,
  `İ = σ δP P - (η + γI + αI) I`, `Ȧ = (1 - σ) δP P - γA A`,
  `Ḣ = (1 - ζ) η I - (γH + αH) H`, `Q̇ = ζ η I - γQ Q`,
  `Ṙ = γI I + γA A + γH H + γQ Q`, `Ḋ = αI I + αH H`,

where `δE` is the rate of leaving latency, `δP` the rate of leaving the
presymptomatic stage, `η` the isolation rate of symptomatic cases, `γX`
recovery rates and `αX` disease-induced death rates. The term `γQ Q` in `Ṙ`
corrects the source's Eq. 1, which prints `Ṙ = γI I + γA A + γH H`: the
source's text says that home-quarantined individuals leave `Q` upon recovery
at rate `γQ` and that recovered individuals enter `R` independently of their
compartment of origin, so the outflow `γQ Q` from `Q` enters `R` and the
right-hand sides sum to zero (`sepiaModel_sum_zero`).

## References

* M. Gatto, E. Bertuzzo, L. Mari, S. Miccoli, L. Carraro, R. Casagrandi,
  A. Rinaldo, "Spread and dynamics of the COVID-19 epidemic in Italy: Effects of
  emergency containment measures", Proceedings of the National Academy of Sciences
  117 (2020) 10484-10491, Materials and Methods, "Epidemiological Model", Eq. 1
  and the force of infection, https://doi.org/10.1073/pnas.2004978117 (PMC7229754).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.SEPIAModel

/-- The nine compartments: susceptible, exposed, presymptomatic infectious,
severely symptomatic infectious, asymptomatic or mildly symptomatic infectious,
hospitalized, home-quarantined, recovered and dead. -/
inductive Compartment where
  | S | E | P | I | A | H | Q | R | D

open Compartment

/-- **SEPIA parameters.** Transmission coefficients, progression and isolation
rates, recovery and death rates (all nonnegative), the severe-symptom
probability `σ ∈ [0,1]` and the home-quarantine fraction `ζ ∈ [0,1]`. -/
structure Params where
  /-- Transmission coefficient of presymptomatic infectious individuals. -/
  βP : ℝ
  /-- Transmission coefficient of severely symptomatic infectious individuals. -/
  βI : ℝ
  /-- Transmission coefficient of asymptomatic or mildly symptomatic individuals. -/
  βA : ℝ
  /-- Rate of leaving latency. -/
  δE : ℝ
  /-- Rate of leaving the presymptomatic stage. -/
  δP : ℝ
  /-- Probability that a presymptomatic individual develops severe symptoms. -/
  σ : ℝ
  /-- Isolation rate of symptomatic cases. -/
  η : ℝ
  /-- Recovery rate of severely symptomatic infectious individuals. -/
  γI : ℝ
  /-- Disease-induced death rate of severely symptomatic infectious individuals. -/
  αI : ℝ
  /-- Recovery rate of asymptomatic or mildly symptomatic individuals. -/
  γA : ℝ
  /-- Fraction of isolated symptomatic individuals quarantined at home. -/
  ζ : ℝ
  /-- Recovery rate of hospitalized individuals. -/
  γH : ℝ
  /-- Disease-induced death rate of hospitalized individuals. -/
  αH : ℝ
  /-- Recovery rate of home-quarantined individuals. -/
  γQ : ℝ
  /-- The presymptomatic transmission coefficient is nonnegative. -/
  βP_nonneg : 0 ≤ βP
  /-- The symptomatic transmission coefficient is nonnegative. -/
  βI_nonneg : 0 ≤ βI
  /-- The asymptomatic transmission coefficient is nonnegative. -/
  βA_nonneg : 0 ≤ βA
  /-- The latency-leaving rate is nonnegative. -/
  δE_nonneg : 0 ≤ δE
  /-- The presymptomatic-leaving rate is nonnegative. -/
  δP_nonneg : 0 ≤ δP
  /-- The isolation rate is nonnegative. -/
  η_nonneg : 0 ≤ η
  /-- The symptomatic recovery rate is nonnegative. -/
  γI_nonneg : 0 ≤ γI
  /-- The symptomatic death rate is nonnegative. -/
  αI_nonneg : 0 ≤ αI
  /-- The asymptomatic recovery rate is nonnegative. -/
  γA_nonneg : 0 ≤ γA
  /-- The hospital recovery rate is nonnegative. -/
  γH_nonneg : 0 ≤ γH
  /-- The hospital death rate is nonnegative. -/
  αH_nonneg : 0 ≤ αH
  /-- The quarantine recovery rate is nonnegative. -/
  γQ_nonneg : 0 ≤ γQ
  /-- The severe-symptom probability lies in `[0,1]`. -/
  σ_mem : σ ∈ Set.Icc (0 : ℝ) 1
  /-- The home-quarantine fraction lies in `[0,1]`. -/
  ζ_mem : ζ ∈ Set.Icc (0 : ℝ) 1

/-- **Force of infection.** `λ = (βP P + βI I + βA A) / (S + E + P + I + A + R)` at the state `x`:
isolated (`H`, `Q`) and dead individuals do not transmit and are excluded from the mixing
denominator. With the convention `x / 0 = 0`, `λ` is `0` when the mixing population
`S + E + P + I + A + R` is `0`. -/
noncomputable def forceOfInfection (p : Params) (x : Compartment → ℝ) : ℝ :=
  (p.βP * x P + p.βI * x I + p.βA * x A) / (x S + x E + x P + x I + x A + x R)

/-- **The SEPIA compartmental model** (Gatto et al. 2020, Eq. 1 and the force of infection): the
vector field on the nine compartments,
`Ṡ = -λS`, `Ė = λS - δE E`, `Ṗ = δE E - δP P`, `İ = σ δP P - (η + γI + αI) I`,
`Ȧ = (1 - σ) δP P - γA A`, `Ḣ = (1 - ζ) η I - (γH + αH) H`, `Q̇ = ζ η I - γQ Q`,
`Ṙ = γI I + γA A + γH H + γQ Q` and `Ḋ = αI I + αH H`, where `λ` is `forceOfInfection`,
`σ` the severe-symptom probability and `ζ` the home-quarantine fraction. The term `γQ Q` in `Ṙ`
corrects the source's Eq. 1.

Source: Gatto et al. (2020), Materials and Methods, "Epidemiological Model". -/
noncomputable def sepiaModel (p : Params) (x : Compartment → ℝ) : Compartment → ℝ
  | S => -(forceOfInfection p x * x S)
  | E => forceOfInfection p x * x S - p.δE * x E
  | P => p.δE * x E - p.δP * x P
  | I => p.σ * p.δP * x P - (p.η + p.γI + p.αI) * x I
  | A => (1 - p.σ) * p.δP * x P - p.γA * x A
  | H => (1 - p.ζ) * p.η * x I - (p.γH + p.αH) * x H
  | Q => p.ζ * p.η * x I - p.γQ * x Q
  | R => p.γI * x I + p.γA * x A + p.γH * x H + p.γQ * x Q
  | D => p.αI * x I + p.αH * x H

/-- The nine right-hand sides of the SEPIA model sum to zero at every state. -/
theorem sepiaModel_sum_zero (p : Params) (x : Compartment → ℝ) :
    sepiaModel p x S + sepiaModel p x E + sepiaModel p x P + sepiaModel p x I +
      sepiaModel p x A + sepiaModel p x H + sepiaModel p x Q + sepiaModel p x R +
      sepiaModel p x D = 0 := by
  simp only [sepiaModel]
  ring

end Domains.Biology.Epidemiology.SEPIAModel
