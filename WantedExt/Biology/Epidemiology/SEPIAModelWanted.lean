/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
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

(`forceOfInfection`; isolated and dead individuals do not transmit and are
excluded from the mixing denominator), the SEPIA model (`sepiaModel`) is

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
right-hand sides sum to zero (`SEPIAModel.sum_zero`).

The force of infection and the nine equations are stated on admissible states
(`Admissible`): every compartment population is nonnegative and the mixing
population `S + E + P + I + A + R` is strictly positive. This domain
restriction is a formalization convention: the source's frequency-dependent
formula is meaningful only where its mixing denominator is positive, and the
compartment populations are counts. The vector field is unconstrained outside
admissible states.

Sources: M. Gatto, E. Bertuzzo, L. Mari, S. Miccoli, L. Carraro, R. Casagrandi,
A. Rinaldo, "Spread and dynamics of the COVID-19 epidemic in Italy: Effects of
emergency containment measures", Proceedings of the National Academy of Sciences
117 (2020) 10484-10491, Materials and Methods, "Epidemiological Model", Eq. 1
and the force of infection, https://doi.org/10.1073/pnas.2004978117 (PMC7229754).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SEPIAModelWanted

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

/-- **Admissible states.** Every compartment population is nonnegative and the
mixing population `S + E + P + I + A + R` is strictly positive, so the
frequency-dependent force of infection is meaningful. This domain restriction
is a formalization convention: the page and the source state no explicit
domain, but their formula divides by the mixing population. -/
def Admissible (x : Compartment → ℝ) : Prop :=
  (∀ c, 0 ≤ x c) ∧ 0 < x S + x E + x P + x I + x A + x R

/-- **Force of infection.** `(βP P + βI I + βA A) / (S + E + P + I + A + R)` on
admissible states: isolated (`H`, `Q`) and dead individuals do not transmit
and are excluded from the mixing denominator, which is positive there. -/
noncomputable def forceOfInfection (p : Params)
    (x : { s : Compartment → ℝ // Admissible s }) : ℝ :=
  (p.βP * x.1 P + p.βI * x.1 I + p.βA * x.1 A) /
    (x.1 S + x.1 E + x.1 P + x.1 I + x.1 A + x.1 R)

/-- **The SEPIA model.** The vector field of the nine equations on admissible
states, together with their right-hand sides, which sum to zero. Outside
admissible states the vector field is unconstrained. -/
structure SEPIAModel (p : Params) where
  /-- The vector field: the right-hand sides of the nine equations. -/
  vectorField : (Compartment → ℝ) → Compartment → ℝ
  /-- `Ṡ = -λS`. -/
  eq_S : ∀ (x) (hx : Admissible x),
    vectorField x S = -(forceOfInfection p ⟨x, hx⟩ * x S)
  /-- `Ė = λS - δE E`. -/
  eq_E : ∀ (x) (hx : Admissible x),
    vectorField x E = forceOfInfection p ⟨x, hx⟩ * x S - p.δE * x E
  /-- `Ṗ = δE E - δP P`. -/
  eq_P : ∀ (x) (_ : Admissible x),
    vectorField x P = p.δE * x E - p.δP * x P
  /-- `İ = σ δP P - (η + γI + αI) I`. -/
  eq_I : ∀ (x) (_ : Admissible x),
    vectorField x I = p.σ * p.δP * x P - (p.η + p.γI + p.αI) * x I
  /-- `Ȧ = (1 - σ) δP P - γA A`. -/
  eq_A : ∀ (x) (_ : Admissible x),
    vectorField x A = (1 - p.σ) * p.δP * x P - p.γA * x A
  /-- `Ḣ = (1 - ζ) η I - (γH + αH) H`. -/
  eq_H : ∀ (x) (_ : Admissible x),
    vectorField x H = (1 - p.ζ) * p.η * x I - (p.γH + p.αH) * x H
  /-- `Q̇ = ζ η I - γQ Q`. -/
  eq_Q : ∀ (x) (_ : Admissible x),
    vectorField x Q = p.ζ * p.η * x I - p.γQ * x Q
  /-- `Ṙ = γI I + γA A + γH H + γQ Q`, including the `γQ Q` inflow that corrects
  the source's Eq. 1. -/
  eq_R : ∀ (x) (_ : Admissible x),
    vectorField x R = p.γI * x I + p.γA * x A + p.γH * x H + p.γQ * x Q
  /-- `Ḋ = αI I + αH H`. -/
  eq_D : ∀ (x) (_ : Admissible x),
    vectorField x D = p.αI * x I + p.αH * x H
  /-- The right-hand sides sum to zero, so the total population is conserved. -/
  sum_zero : ∀ (x) (_ : Admissible x), vectorField x S + vectorField x E +
    vectorField x P + vectorField x I + vectorField x A + vectorField x H +
    vectorField x Q + vectorField x R + vectorField x D = 0

/-- **The SEPIA compartmental model** (Gatto et al. 2020, Eq. 1 and the force of
infection): the vector field on the nine compartments whose components on
admissible states are the nine right-hand sides above, summing to zero. `σ` is
the severe-symptom probability, `ζ` the home-quarantine fraction, and `λ` the
frequency-dependent force of infection.

Source: Gatto et al. (2020), Materials and Methods, "Epidemiological Model". -/
def_wanted sepiaModel (p : Params) : SEPIAModel p

end WantedExt.Biology.Epidemiology.SEPIAModelWanted
