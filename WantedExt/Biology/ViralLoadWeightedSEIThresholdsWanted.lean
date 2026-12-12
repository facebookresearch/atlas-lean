/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Viral-load-weighted SEI threshold dynamics

The nested within-host/between-host model and threshold results of Chhetri and Dasu (2024).
-/

@[expose] public section

namespace WantedExt.Biology.ViralLoadWeightedSEIThresholdsWanted

open Filter MeasureTheory Set Topology intervalIntegral

noncomputable section

/-- The between-host compartments `(S, E, I)`: susceptible, exposed and infectious hosts. -/
abbrev State := Fin 3 → ℝ

/-- Parameters of the nested viral-load-weighted SEI model. The within-host infected-cell
trajectory `Ustar` is observed over `[d1, d2]`; `alpha` is the virion production rate per infected
cell, `clearance` the immune clearance rate of virions and `muV` their natural decay rate. The
between-host parameters are recruitment `Lambda`, transmission `beta`, natural mortality `mu`,
progression `pi`, exposed and infectious recovery `gamma1` and `gamma2`, and disease-induced death
coefficient `d`. -/
structure Params where
  /-- Recruitment rate `Λ`. -/
  Lambda : ℝ
  /-- Between-host transmission coefficient `β`. -/
  beta : ℝ
  /-- Virion production rate per infected cell `α`. -/
  alpha : ℝ
  /-- Immune clearance rate of virions `y`. -/
  clearance : ℝ
  /-- Natural virion decay rate `μ_v`. -/
  muV : ℝ
  /-- Beginning `d₁` of the infectious window. -/
  d1 : ℝ
  /-- End `d₂` of the infectious window. -/
  d2 : ℝ
  /-- Within-host infected-cell trajectory `U*`. -/
  Ustar : ℝ → ℝ
  /-- Natural host mortality rate `μ`. -/
  mu : ℝ
  /-- Progression rate `π` from exposed to infectious. -/
  pi : ℝ
  /-- Recovery rate `γ₁` from the exposed compartment. -/
  gamma1 : ℝ
  /-- Recovery rate `γ₂` from the infectious compartment. -/
  gamma2 : ℝ
  /-- Disease-induced death coefficient `d`. -/
  d : ℝ

/-- The viral-load weight
`N_h = α (∫_{d₁}^{d₂} U*(s) ds) / (y + μ_v)` supplied by the within-host model. -/
def Params.Nh (P : Params) : ℝ :=
  P.alpha * (∫ s in P.d1..P.d2, P.Ustar s) / (P.clearance + P.muV)

/-- The biological assumptions: all rates are positive, the infectious window has positive length,
and the integrable within-host infected-cell trajectory is positive throughout that window. -/
def Params.Positive (P : Params) : Prop :=
  0 < P.Lambda ∧ 0 < P.beta ∧ 0 < P.alpha ∧ 0 < P.clearance ∧ 0 < P.muV ∧
    0 ≤ P.d1 ∧ P.d1 < P.d2 ∧ IntervalIntegrable P.Ustar volume P.d1 P.d2 ∧
    (∀ s ∈ Icc P.d1 P.d2, 0 < P.Ustar s) ∧ 0 < P.mu ∧ 0 < P.pi ∧
    0 < P.gamma1 ∧ 0 < P.gamma2 ∧ 0 < P.d

/-- The basic reproduction number
`R₀ = β N_h Λ π / (μ (μ + π + γ₁) (μ + γ₂ + d N_h))`. -/
def Params.R0 (P : Params) : ℝ :=
  P.beta * P.Nh * P.Lambda * P.pi /
    (P.mu * (P.mu + P.pi + P.gamma1) * (P.mu + P.gamma2 + P.d * P.Nh))

/-- The SEI vector field
`(Λ - β N_h S I - μ S, β N_h S I - (μ + π + γ₁) E,
π E - (μ + γ₂ + d N_h) I)`. -/
def Params.field (P : Params) (x : State) : State :=
  ![P.Lambda - P.beta * P.Nh * x 0 * x 2 - P.mu * x 0,
    P.beta * P.Nh * x 0 * x 2 - (P.mu + P.pi + P.gamma1) * x 1,
    P.pi * x 1 - (P.mu + P.gamma2 + P.d * P.Nh) * x 2]

/-- A forward solution of the viral-load-weighted SEI model. -/
def Params.IsSolution (P : Params) (x : ℝ → State) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (P.field (x t)) t

/-- All three population coordinates are nonnegative. -/
def NonnegativeState (x : State) : Prop := ∀ i, 0 ≤ x i

/-- All three population coordinates are strictly positive. -/
def PositiveState (x : State) : Prop := ∀ i, 0 < x i

/-- The positively invariant region
`Ω = {(S, E, I) ∈ ℝ³₊ | S + E + I ≤ Λ / μ}`. -/
def Params.feasibleRegion (P : Params) : Set State :=
  {x | NonnegativeState x ∧ x 0 + x 1 + x 2 ≤ P.Lambda / P.mu}

/-- The infection-free equilibrium `(Λ / μ, 0, 0)`. -/
def Params.infectionFree (P : Params) : State := ![P.Lambda / P.mu, 0, 0]

/-- The endemic equilibrium. Writing
`I* = μ (R₀ - 1) / (β N_h)`, this is
`(Λ / (β N_h I* + μ), (μ + γ₂ + d N_h) I* / π, I*)`. -/
def Params.endemic (P : Params) : State :=
  let Istar := P.mu * (P.R0 - 1) / (P.beta * P.Nh)
  ![P.Lambda / (P.beta * P.Nh * Istar + P.mu),
    (P.mu + P.gamma2 + P.d * P.Nh) * Istar / P.pi, Istar]

/-- A state is an equilibrium of the SEI field. -/
def Params.IsEquilibrium (P : Params) (e : State) : Prop := P.field e = 0

/-- A positive equilibrium is the only equilibrium in the open positive octant. -/
def Params.IsUniquePositiveEquilibrium (P : Params) (e : State) : Prop :=
  P.IsEquilibrium e ∧ PositiveState e ∧
    ∀ z, P.IsEquilibrium z → PositiveState z → z = e

/-- Lyapunov stability relative to a set of biologically admissible initial states. -/
def Params.IsLyapunovStableOn (P : Params) (D : Set State) (e : State) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, P.IsSolution x → x 0 ∈ D → dist (x 0) e < δ →
    ∀ t, 0 ≤ t → dist (x t) e < ε

/-- Local asymptotic stability relative to a set of initial states. -/
def Params.IsLocallyAsymptoticallyStableOn (P : Params) (D : Set State) (e : State) : Prop :=
  P.IsLyapunovStableOn D e ∧
    ∃ δ > 0, ∀ x, P.IsSolution x → x 0 ∈ D → dist (x 0) e < δ →
      Tendsto x atTop (𝓝 e)

/-- Global asymptotic stability relative to a set of initial states. -/
def Params.IsGloballyAsymptoticallyStableOn (P : Params) (D : Set State) (e : State) : Prop :=
  P.IsLyapunovStableOn D e ∧
    ∀ x, P.IsSolution x → x 0 ∈ D → Tendsto x atTop (𝓝 e)

/-- Instability relative to a set of biologically admissible initial states. -/
def Params.IsUnstableOn (P : Params) (D : Set State) (e : State) : Prop :=
  ¬P.IsLyapunovStableOn D e

/-- Positive invariance of a set under every forward solution. -/
def Params.IsPositivelyInvariant (P : Params) (D : Set State) : Prop :=
  ∀ x, P.IsSolution x → x 0 ∈ D → ∀ t, 0 ≤ t → x t ∈ D

/-- Attraction to the feasible region: every nonnegative solution eventually enters every
`ε`-enlargement of the population bound `S + E + I ≤ Λ / μ`. -/
def Params.FeasibleRegionAttracts (P : Params) : Prop :=
  ∀ x, P.IsSolution x → NonnegativeState (x 0) → ∀ ε > 0,
    ∃ T ≥ 0, ∀ t ≥ T, x t 0 + x t 1 + x t 2 ≤ P.Lambda / P.mu + ε

/-- Replace the transmission coefficient while holding every other parameter fixed. -/
def Params.withBeta (P : Params) (beta : ℝ) : Params := { P with beta := beta }

/-- The transmission coefficient at which `R₀ = 1`. -/
def Params.betaCritical (P : Params) : ℝ :=
  P.mu * (P.mu + P.pi + P.gamma1) * (P.mu + P.gamma2 + P.d * P.Nh) /
    (P.Nh * P.Lambda * P.pi)

/-- Forward transcritical bifurcation at `β = β*`: the endemic and infection-free branches meet at
`β*`; below it the infection-free equilibrium is globally asymptotically stable, while above it
the infection-free equilibrium is unstable and the unique positive endemic equilibrium is locally
asymptotically stable. -/
def Params.HasForwardTranscriticalBifurcation (P : Params) : Prop :=
  0 < P.betaCritical ∧
    (P.withBeta P.betaCritical).endemic = (P.withBeta P.betaCritical).infectionFree ∧
    (∀ beta, 0 < beta → beta < P.betaCritical →
      (P.withBeta beta).IsGloballyAsymptoticallyStableOn
        (P.withBeta beta).feasibleRegion (P.withBeta beta).infectionFree) ∧
    ∀ beta, P.betaCritical < beta →
      (P.withBeta beta).IsUnstableOn
          (P.withBeta beta).feasibleRegion (P.withBeta beta).infectionFree ∧
        (P.withBeta beta).IsUniquePositiveEquilibrium (P.withBeta beta).endemic ∧
        (P.withBeta beta).IsLocallyAsymptoticallyStableOn
          (P.withBeta beta).feasibleRegion (P.withBeta beta).endemic

/-- **Viral-load-weighted SEI model and its threshold dynamics.** Let the within-host infected-cell
trajectory `U*` be positive on an infectious window `[d₁, d₂]`, and set
`N_h = α ∫_{d₁}^{d₂} U*(s) ds / (y + μ_v)`. For positive model parameters:

* `N_h > 0`, and every solution with positive initial populations remains positive;
* `Ω = {(S, E, I) ∈ ℝ³₊ | S + E + I ≤ Λ / μ}` is positively invariant and attracts every
  nonnegative solution;
* the infection-free equilibrium `(Λ / μ, 0, 0)` is globally asymptotically stable in `Ω` when
  `R₀ < 1` and unstable when `R₀ > 1`, where
  `R₀ = β N_h Λ π / (μ (μ + π + γ₁) (μ + γ₂ + d N_h))`;
* when `R₀ > 1`, the displayed endemic equilibrium is the unique positive equilibrium and is
  locally asymptotically stable;
* varying `β` gives a forward transcritical bifurcation at `R₀ = 1`.

All within-host quantities enter the between-host field and threshold only through the single
viral-load weight `N_h`.

Source: Bishal Chhetri and Krishna Kiran Vamsi Dasu, "Stability and bifurcation analysis of a
nested multi-scale model for COVID-19 viral infection", *Computational and Mathematical
Biophysics* 12 (2024), 20240006, https://doi.org/10.1515/cmb-2024-0006; arXiv:2108.12150,
Sections 2.2--2.4, especially equations (2.17)--(2.20), Theorems 3, 5 and 8,
https://doi.org/10.48550/arXiv.2108.12150. -/
theorem_wanted viralLoadWeightedSEI_threshold_dynamics (P : Params) (hP : P.Positive) :
    0 < P.Nh ∧
      (∀ x, P.IsSolution x → PositiveState (x 0) →
        ∀ t, 0 ≤ t → PositiveState (x t)) ∧
      P.IsPositivelyInvariant P.feasibleRegion ∧ P.FeasibleRegionAttracts ∧
      P.IsEquilibrium P.infectionFree ∧
      (P.R0 < 1 →
        P.IsGloballyAsymptoticallyStableOn P.feasibleRegion P.infectionFree) ∧
      (1 < P.R0 →
        P.IsUnstableOn P.feasibleRegion P.infectionFree ∧
          P.IsUniquePositiveEquilibrium P.endemic ∧
          P.IsLocallyAsymptoticallyStableOn P.feasibleRegion P.endemic) ∧
      P.HasForwardTranscriticalBifurcation

end

end WantedExt.Biology.ViralLoadWeightedSEIThresholdsWanted
