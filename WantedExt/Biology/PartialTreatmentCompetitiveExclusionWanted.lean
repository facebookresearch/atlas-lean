/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIS
public import Domains.Biology.Dynamics.TuringBranches
public import Mathlib.Analysis.ODE.Basic

/-!
# Competitive exclusion under partial treatment
-/

@[expose] public section

namespace WantedExt.Biology.PartialTreatmentCompetitiveExclusionWanted

open Filter Matrix
open scoped Topology

/-- Infection proportions in the order `(w_u, w_t, r_u, r_t)`. -/
abbrev State := Fin 4 → ℝ

/-- Nonnegative infections within the untreated and treated population capacities. -/
def stateSpace (f : ℝ) : Set State :=
  {x | (∀ i, 0 ≤ x i) ∧ x 0 + x 2 ≤ 1 - f ∧ x 1 + x 3 ≤ f}

/-- The well-mixed SIS system without co-infection or super-infection. -/
noncomputable def field (κ g f ε c : ℝ) (x : State) : State :=
  ![κ * (x 0 + (1 - ε) * x 1) * ((1 - f) - x 0 - x 2) - g * x 0,
    κ * (x 0 + (1 - ε) * x 1) * (f - x 1 - x 3) - g * x 1,
    κ * (1 - c) * (x 2 + x 3) * ((1 - f) - x 0 - x 2) - g * x 2,
    κ * (1 - c) * (x 2 + x 3) * (f - x 1 - x 3) - g * x 3]

/-- Sensitive-strain new-infection matrix at the infection-free equilibrium. -/
noncomputable def sensitiveInfections (κ f ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![κ * (1 - f), κ * (1 - f) * (1 - ε);
     κ * f, κ * f * (1 - ε)]

/-- Resistant-strain new-infection matrix at the infection-free equilibrium. -/
noncomputable def resistantInfections (κ f c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![κ * (1 - c) * (1 - f), κ * (1 - c) * (1 - f);
     κ * (1 - c) * f, κ * (1 - c) * f]

/-- Sensitive-only endemic state with total prevalence `1 - 1 / R`. -/
noncomputable def sensitiveEndemic (f R : ℝ) : State :=
  ![(1 - f) * (1 - 1 / R), f * (1 - 1 / R), 0, 0]

/-- Resistant-only endemic state with total prevalence `1 - 1 / R`. -/
noncomputable def resistantEndemic (f R : ℝ) : State :=
  ![0, 0, (1 - f) * (1 - 1 / R), f * (1 - 1 / R)]

/-- Local attraction relative to the physical state space by every forward solution. -/
def IsLocallyAttracting (κ g f ε c : ℝ) (e : State) : Prop :=
  ∃ δ > 0, ∀ x : ℝ → State,
    IsIntegralCurveOn x (fun _ => field κ g f ε c) (Set.Ici 0) →
    x 0 ∈ stateSpace f → dist (x 0) e < δ → Tendsto x atTop (𝓝 e)

/-- **Competitive exclusion under partial treatment.** In the four-compartment well-mixed
SIS model, with positive transmission and recovery, coverage `f ∈ [0, 1]`, efficacy
`ε ∈ (0, 1)` and resistance cost `c ∈ (0, 1)`, the next-generation reproduction numbers
are `R_w = κ (1 - ε f) / g` and `R_r = κ (1 - c) / g`.

Every physical initial state has a global forward solution staying physical. If both
numbers are below one, every such solution tends to the infection-free state, which is
the only physical equilibrium. If one number strictly exceeds both one and the other
number, and that strain is initially present, the solution tends to its single-strain
endemic equilibrium, with total prevalence `1 - 1 / R`, and the other strain vanishes.
The resistant strain has the strict advantage exactly when `ε f > c`. With both strains
initially present and `R_r > 1`, convergence to the resistant-only equilibrium is equivalent
to that inequality.

The persistence threshold and initial-presence conditions qualify the takeover wording:
an absent strain cannot invade, and below threshold both strains vanish. Equal reproduction
numbers can support a neutral family of mixed equilibria. Thus absence of stable coexistence
means absence of an asymptotically stable mixed equilibrium: no physical equilibrium with
both strains present locally attracts all physical forward solutions. Coverage endpoints
are included, and the derivative at time zero is taken within `[0, ∞)`.

Source: M. S. Krieger, C. E. Denison, T. L. Anderson, M. A. Nowak and A. L. Hill,
"Population structure across scales facilitates coexistence and spatial heterogeneity of
antibiotic-resistant infections", PLoS Computational Biology 16 (2020), e1008010,
Results ("Absence of coexistence in an unstructured population", Figure 3A–C) and Methods
("Model equations", Equation 1). https://doi.org/10.1371/journal.pcbi.1008010 -/
theorem_wanted competitive_exclusion (κ g f ε c : ℝ)
    (hκ : 0 < κ) (hg : 0 < g) (hf : f ∈ Set.Icc 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (hc : c ∈ Set.Ioo 0 1) :
    let Rw := MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
      (sensitiveInfections κ f ε) (g • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let Rr := MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
      (resistantInfections κ f c) (g • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    Rw = κ * (1 - ε * f) / g ∧
    Rr = κ * (1 - c) / g ∧
    (Rw < Rr ↔ c < ε * f) ∧
    (∀ x₀ ∈ stateSpace f, ∃ x : ℝ → State, x 0 = x₀ ∧
      IsIntegralCurveOn x (fun _ => field κ g f ε c) (Set.Ici 0) ∧
      ∀ t, 0 ≤ t → x t ∈ stateSpace f) ∧
    (∀ x : ℝ → State,
      IsIntegralCurveOn x (fun _ => field κ g f ε c) (Set.Ici 0) →
      x 0 ∈ stateSpace f →
      (∀ t, 0 ≤ t → x t ∈ stateSpace f) ∧
      (Rw < 1 → Rr < 1 → Tendsto x atTop (𝓝 0)) ∧
      (1 < Rw → Rr < Rw → 0 < x 0 0 + x 0 1 →
        Tendsto x atTop (𝓝 (sensitiveEndemic f Rw))) ∧
      (1 < Rr → Rw < Rr → 0 < x 0 2 + x 0 3 →
        Tendsto x atTop (𝓝 (resistantEndemic f Rr))) ∧
      (1 < Rr → 0 < x 0 0 + x 0 1 → 0 < x 0 2 + x 0 3 →
        (Tendsto x atTop (𝓝 (resistantEndemic f Rr)) ↔ c < ε * f))) ∧
    (Rw < 1 → Rr < 1 →
      ∀ e ∈ stateSpace f, field κ g f ε c e = 0 → e = 0) ∧
    (1 < Rw → sensitiveEndemic f Rw ∈ stateSpace f ∧
      field κ g f ε c (sensitiveEndemic f Rw) = 0) ∧
    (1 < Rr → resistantEndemic f Rr ∈ stateSpace f ∧
      field κ g f ε c (resistantEndemic f Rr) = 0) ∧
    (∀ e ∈ stateSpace f, field κ g f ε c e = 0 →
      0 < e 0 + e 1 → 0 < e 2 + e 3 → ¬ IsLocallyAttracting κ g f ε c e)

end WantedExt.Biology.PartialTreatmentCompetitiveExclusionWanted
