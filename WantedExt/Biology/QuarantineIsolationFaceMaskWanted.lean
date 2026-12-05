/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Quarantine–isolation model with face-mask use

The population partition, infection force and nine equations of Ngonghala et al. (2020),
with the stated susceptible-only equilibrium line.
-/

@[expose] public section

namespace WantedExt.Biology.QuarantineIsolationFaceMaskWanted

/-- The nine living compartments, ordered as `(S_u, S_q, E_u, E_q, I_u, I_a, I_h, I_icu, R)`. -/
structure State where
  /-- Non-quarantined susceptibles. -/
  Su : ℝ
  /-- Quarantined susceptibles. -/
  Sq : ℝ
  /-- Non-quarantined exposed individuals. -/
  Eu : ℝ
  /-- Quarantined exposed individuals. -/
  Eq : ℝ
  /-- Symptomatic infectious individuals. -/
  Iu : ℝ
  /-- Asymptomatic or mildly symptomatic infectious individuals. -/
  Ia : ℝ
  /-- Hospitalized or isolated individuals. -/
  Ih : ℝ
  /-- Individuals in intensive care. -/
  Iicu : ℝ
  /-- Recovered individuals. -/
  R : ℝ

/-- The living population `N`, partitioned into the nine compartments. Disease-induced
deaths can decrease this total; closure excludes recruitment and migration. -/
def population (x : State) : ℝ :=
  x.Su + x.Sq + x.Eu + x.Eq + x.Iu + x.Ia + x.Ih + x.Iicu + x.R

/-- Nonnegative sizes of all nine compartments. -/
def State.Nonnegative (x : State) : Prop :=
  0 ≤ x.Su ∧ 0 ≤ x.Sq ∧ 0 ≤ x.Eu ∧ 0 ≤ x.Eq ∧ 0 ≤ x.Iu ∧
    0 ≤ x.Ia ∧ 0 ≤ x.Ih ∧ 0 ≤ x.Iicu ∧ 0 ≤ x.R

/-- Parameters of the quarantine–isolation model with face-mask use. -/
structure Params where
  /-- Effective contact rate. -/
  β : ℝ
  /-- Fraction of the public wearing masks. -/
  cM : ℝ
  /-- Mask efficacy. -/
  εM : ℝ
  /-- Relative infectiousness of asymptomatic cases. -/
  ηa : ℝ
  /-- Relative infectiousness of hospitalized or isolated cases. -/
  ηh : ℝ
  /-- Efficacy of quarantine, isolation and intensive care in removing individuals from mixing. -/
  θq : ℝ
  /-- Per-contact probability of infection. -/
  p : ℝ
  /-- Fraction of traced contacts infected when quarantined. -/
  q : ℝ
  /-- Fraction of quarantined exposed cases progressing to hospitalization or isolation. -/
  r : ℝ
  /-- Fraction of non-quarantined exposed cases progressing to symptomatic infection. -/
  f1 : ℝ
  /-- Fraction of non-quarantined exposed cases progressing to hospitalization or isolation. -/
  f2 : ℝ
  /-- Residual susceptibility of quarantined susceptibles. -/
  θj : ℝ
  /-- Release rate of quarantined susceptibles. -/
  ψq : ℝ
  /-- Progression rate of non-quarantined exposed cases. -/
  σu : ℝ
  /-- Progression rate of quarantined exposed cases. -/
  σq : ℝ
  /-- Contact-tracing rate moving exposed cases into quarantine. -/
  αu : ℝ
  /-- Hospitalization or isolation rate of symptomatic cases. -/
  φu : ℝ
  /-- Detection rate moving asymptomatic cases into isolation. -/
  σa : ℝ
  /-- Rate of admission from hospitalization to intensive care. -/
  νh : ℝ
  /-- Recovery rate of symptomatic cases. -/
  γu : ℝ
  /-- Recovery rate of hospitalized or isolated cases. -/
  γh : ℝ
  /-- Recovery rate of asymptomatic cases. -/
  γa : ℝ
  /-- Recovery rate of intensive-care cases. -/
  γicu : ℝ
  /-- Disease-induced mortality rate of symptomatic cases. -/
  δu : ℝ
  /-- Disease-induced mortality rate of hospitalized or isolated cases. -/
  δh : ℝ
  /-- Disease-induced mortality rate of asymptomatic cases. -/
  δa : ℝ
  /-- Disease-induced mortality rate of intensive-care cases. -/
  δicu : ℝ

/-- Epidemiological parameter bounds. The three progression fractions are `f1`, `f2` and
`1 - f1 - f2`; their consistency requires `f1 + f2 ≤ 1`. -/
structure Params.Admissible (P : Params) : Prop where
  maskCoverage : P.cM ∈ Set.Ioc 0 1
  maskEfficacy : P.εM ∈ Set.Ioc 0 1
  asymptomaticInfectiousness : P.ηa ∈ Set.Ioo 0 1
  isolatedInfectiousness : P.ηh ∈ Set.Ioo 0 1
  quarantineEfficacy : P.θq ∈ Set.Ioc 0 1
  infectionProbability : P.p ∈ Set.Ioc 0 1
  infectedTracedFraction : P.q ∈ Set.Icc 0 1
  isolatedProgressionFraction : P.r ∈ Set.Icc 0 1
  symptomaticFraction : P.f1 ∈ Set.Icc 0 1
  hospitalizedFraction : P.f2 ∈ Set.Icc 0 1
  progressionFractions : P.f1 + P.f2 ≤ 1
  residualSusceptibility : P.θj ∈ Set.Icc 0 1
  rates : ∀ v ∈ [P.β, P.ψq, P.σu, P.σq, P.αu, P.φu, P.σa, P.νh,
    P.γu, P.γh, P.γa, P.γicu, P.δu, P.δh, P.δa, P.δicu], 0 ≤ v

/-- The population available for mixing, `N - θ_q (E_q + I_h + I_icu)`. -/
noncomputable def mixingPopulation (P : Params) (x : State) : ℝ :=
  population x - P.θq * (x.Eq + x.Ih + x.Iicu)

/-- Force of infection. Epidemiological trajectories below require a positive denominator;
the formula uses Lean's total division outside that domain. -/
noncomputable def forceOfInfection (P : Params) (x : State) : ℝ :=
  P.β * (1 - P.εM * P.cM) * (x.Iu + P.ηa * x.Ia + P.ηh * x.Ih) /
    mixingPopulation P x

/-- The nine right-hand sides of Ngonghala et al. (2020), Eq. (2.1). -/
noncomputable def field (P : Params) (x : State) : State :=
  let infection :=  forceOfInfection P x
  { Su := -((1 - P.p) + (1 - P.q) * P.p + P.q * P.p) * infection * x.Su + P.ψq * x.Sq
    Sq := (1 - P.p) * infection * x.Su - (P.θj * infection + P.ψq) * x.Sq
    Eu := (1 - P.q) * P.p * infection * x.Su - (P.σu + P.αu) * x.Eu
    Eq := P.q * P.p * infection * x.Su + P.αu * x.Eu + P.θj * infection * x.Sq - P.σq * x.Eq
    Iu := P.f1 * P.σu * x.Eu - (P.γu + P.φu + P.δu) * x.Iu
    Ia := (1 - P.f1 - P.f2) * P.σu * x.Eu + (1 - P.r) * P.σq * x.Eq -
      (P.γa + P.σa + P.δa) * x.Ia
    Ih := P.f2 * P.σu * x.Eu + P.r * P.σq * x.Eq + P.φu * x.Iu + P.σa * x.Ia -
      (P.γh + P.νh + P.δh) * x.Ih
    Iicu := P.νh * x.Ih - (P.γicu + P.δicu) * x.Iicu
    R := P.γu * x.Iu + P.γh * x.Ih + P.γa * x.Ia + P.γicu * x.Iicu }

/-- A nonnegative trajectory satisfying Eq. (2.1) on `[0, ∞)`, with population
`N(t) = population (x t)` and positive mixing population. Derivatives at `0` are taken within
`[0, ∞)`. The domain restriction excludes states where the displayed infection force is
undefined as an ordinary quotient. -/
structure IsSolution (P : Params) (x : ℝ → State) : Prop where
  nonnegative : ∀ t, 0 ≤ t → (x t).Nonnegative
  mixing_pos : ∀ t, 0 ≤ t → 0 < mixingPopulation P (x t)
  susceptible_u : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (x s).Su) (field P (x t)).Su (Set.Ici 0) t
  susceptible_q : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (x s).Sq) (field P (x t)).Sq (Set.Ici 0) t
  exposed_u : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (x s).Eu) (field P (x t)).Eu (Set.Ici 0) t
  exposed_q : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (x s).Eq) (field P (x t)).Eq (Set.Ici 0) t
  infectious_u : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (x s).Iu) (field P (x t)).Iu (Set.Ici 0) t
  infectious_h : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (x s).Ih) (field P (x t)).Ih (Set.Ici 0) t
  infectious_a : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (x s).Ia) (field P (x t)).Ia (Set.Ici 0) t
  intensiveCare : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (x s).Iicu) (field P (x t)).Iicu (Set.Ici 0) t
  recovered : ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => (x s).R) (field P (x t)).R (Set.Ici 0) t

/-- The susceptible-only state `(S_u(0), 0, …, 0)`. -/
def diseaseFree (s0 : ℝ) : State :=
  ⟨s0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The quarantine–isolation model with face-mask use has the line of disease-free equilibria
`(S_u(0), 0, …, 0)`: for every admissible parameter set and `S_u(0) > 0`, all nine rates vanish
there and the constant trajectory satisfies the nine equations. The model is `field` with
the population partition `population` and the force `forceOfInfection`; `IsSolution` specifies
the epidemiological domain and the differential equations. Fractions `q`, `r`, `f1`, `f2` lie
in `[0, 1]`, and `f1 + f2 ≤ 1` makes the complementary progression fraction nonnegative.
The positive mixing-domain restriction makes the displayed quotient meaningful; on this line
it reduces to `S_u(0) > 0`. No uniqueness or stability of equilibria is asserted.

Source: C. N. Ngonghala, E. Iboi, S. Eikenberry, M. Scotch, C. R. MacIntyre, M. H. Bonds and
A. B. Gumel, "Mathematical assessment of the impact of non-pharmaceutical interventions on
curtailing the 2019 novel Coronavirus", Mathematical Biosciences 325 (2020), 108364,
Section 2, Eq. (2.1) and the force of infection, https://doi.org/10.1016/j.mbs.2020.108364. -/
theorem_wanted diseaseFree_isSolution (P : Params) (hP : P.Admissible)
    (s0 : ℝ) (hs0 : 0 < s0) :
    field P (diseaseFree s0) = diseaseFree 0 ∧ IsSolution P (fun _ => diseaseFree s0)

end WantedExt.Biology.QuarantineIsolationFaceMaskWanted
