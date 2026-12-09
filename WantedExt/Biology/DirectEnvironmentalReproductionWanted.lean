/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Dynamics.LaSalle
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace WantedExt.Biology.DirectEnvironmentalReproductionWanted

open Filter Topology

/-- Recruitment, mortality, transmission, progression, recovery, waning, shedding and decay
parameters of Asamoah et al. (2020), model (1). The fractions are `γ` and `φ`. -/
structure Params where
  Λ : ℝ
  ω : ℝ
  α : ℝ
  β : ℝ
  η : ℝ
  β₁ : ℝ
  k₁ : ℝ
  k₂ : ℝ
  γ : ℝ
  v₁ : ℝ
  v₂ : ℝ
  φ : ℝ
  ε : ℝ
  ρ : ℝ
  m₁ : ℝ
  m₂ : ℝ
  τ₁ : ℝ

/-- Positive rates and infectiousness, with the branching fractions in `(0, 1)`. -/
def Admissible (P : Params) : Prop :=
  0 < P.Λ ∧ 0 < P.ω ∧ 0 < P.α ∧ 0 < P.β ∧ 0 < P.η ∧ 0 < P.β₁ ∧
    0 < P.k₁ ∧ 0 < P.k₂ ∧ 0 < P.γ ∧ P.γ < 1 ∧ 0 < P.v₁ ∧ 0 < P.v₂ ∧
    0 < P.φ ∧ P.φ < 1 ∧ 0 < P.ε ∧ 0 < P.ρ ∧ 0 < P.m₁ ∧ 0 < P.m₂ ∧ 0 < P.τ₁

namespace Params

/-- Total exit rate from the exposed class. -/
noncomputable def T₁ (P : Params) : ℝ := P.k₁ * P.γ + P.k₂ * (1 - P.γ) + P.ω

/-- Progression rate from exposed to asymptomatic hosts. -/
noncomputable def X₁ (P : Params) : ℝ := P.k₂ * (1 - P.γ)

/-- Total exit rate from the asymptomatic class. -/
noncomputable def C₁ (P : Params) : ℝ := P.ω + P.v₁ * P.φ + P.v₂ * (1 - P.φ)

/-- Total exit rate from the symptomatic class. -/
noncomputable def Y₁ (P : Params) : ℝ := P.α + P.ε + P.ω

/-- Product of the progression rates along `E → A → I`. -/
noncomputable def Q₁ (P : Params) : ℝ := P.X₁ * P.v₁ * P.φ

/-- Model (1), in coordinate order `(S, E, A, I, R, V)`:
$\dot S = \Lambda - \omega S - \beta(I + \eta A) S - \beta_1 V S + \rho R$,
$\dot E = \beta(I + \eta A) S + \beta_1 V S - T_1 E$,
$\dot A = X_1 E - C_1 A$,
$\dot I = k_1\gamma E + v_1\phi A - Y_1 I$,
$\dot R = v_2(1-\phi) A + \epsilon I - (\rho + \omega) R$ and
$\dot V = m_1 A + m_2 I - \tau_1 V$. -/
noncomputable def field (P : Params) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![P.Λ - P.ω * x 0 - P.β * (x 3 + P.η * x 2) * x 0 - P.β₁ * x 5 * x 0
      + P.ρ * x 4,
    P.β * (x 3 + P.η * x 2) * x 0 + P.β₁ * x 5 * x 0 - P.T₁ * x 1,
    P.X₁ * x 1 - P.C₁ * x 2,
    P.k₁ * P.γ * x 1 + P.v₁ * P.φ * x 2 - P.Y₁ * x 3,
    P.v₂ * (1 - P.φ) * x 2 + P.ε * x 3 - (P.ρ + P.ω) * x 4,
    P.m₁ * x 2 + P.m₂ * x 3 - P.τ₁ * x 5]

/-- The disease-free state, with susceptible population `Λ / ω`. -/
noncomputable def diseaseFree (P : Params) : Fin 6 → ℝ := ![P.Λ / P.ω, 0, 0, 0, 0, 0]

/-- The biologically feasible region: nonnegative coordinates and total host population
at most `Λ / ω`; the environmental coordinate is nonnegative. -/
def Feasible (P : Params) (x : Fin 6 → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 + x 4 ≤ P.Λ / P.ω

/-- New infections at the disease-free state, in infected-coordinate order `(E, A, I, V)`.
Only the exposed class receives new infections. -/
noncomputable def newInfectionMatrix (P : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, (P.Λ / P.ω) * P.η * P.β, (P.Λ / P.ω) * P.β, (P.Λ / P.ω) * P.β₁;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- The transfer matrix in infected-coordinate order `(E, A, I, V)`, with infected dynamics
given by new infections minus transfers. -/
noncomputable def transitionMatrix (P : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![P.T₁, 0, 0, 0;
     -P.X₁, P.C₁, 0, 0;
     -(P.k₁ * P.γ), -(P.v₁ * P.φ), P.Y₁, 0;
     0, -P.m₁, -P.m₂, P.τ₁]

/-- Direct infections seeded during the asymptomatic stage. -/
noncomputable def R_A (P : Params) : ℝ :=
  P.Λ / (P.ω * P.T₁) * (P.β * (P.η * P.X₁ / P.C₁))

/-- Direct infections seeded during the symptomatic stage, including progression through `A`.
-/
noncomputable def R_I (P : Params) : ℝ :=
  P.Λ / (P.ω * P.T₁) * (P.β * (P.k₁ * P.γ / P.Y₁ + P.Q₁ / (P.Y₁ * P.C₁)))

/-- Environmental infections seeded by asymptomatic shedding. -/
noncomputable def R_Ae (P : Params) : ℝ :=
  P.Λ / (P.ω * P.T₁) * (P.β₁ * (P.m₁ * P.X₁ / (P.τ₁ * P.C₁)))

/-- Environmental infections seeded by symptomatic shedding, including progression through `A`.
-/
noncomputable def R_Ie (P : Params) : ℝ :=
  P.Λ / (P.ω * P.T₁) *
    (P.β₁ * (P.m₂ * P.k₁ * P.γ / (P.τ₁ * P.Y₁) + P.m₂ * P.Q₁ / (P.τ₁ * P.Y₁ * P.C₁)))

end Params

/-- **Reproduction-number decomposition and the disease-free threshold.** For positive
parameters with branching fractions `0 < γ, φ < 1`, the next-generation spectral radius for
infected classes `(E, A, I, V)` equals the displayed direct-plus-environmental formula and
the sum `R_A + R_I + R_Ae + R_Ie`. The branching-fraction bounds make explicit their
probabilistic interpretation in model (1).

The disease-free state is an equilibrium. When the spectral radius is below one, every
feasible initial state has a forward solution, all forward solutions from feasible states
remain feasible and converge to that equilibrium, and it is Lyapunov stable relative to the
feasible region. Here feasibility means nonnegative states with host population at most
`Λ / ω`; no upper bound on the initial environmental load is required.

Source: J. K. K. Asamoah, M. A. Owusu, Z. Jin, F. T. Oduro, A. Abidemi and E. O. Gyasi,
"Global stability and cost-effectiveness analysis of COVID-19 considering the impact of the
environment: using data from Ghana", Chaos, Solitons & Fractals 140 (2020), 110103,
Section 2, model (1), Eqs. (9)–(11) and Theorem 4,
https://doi.org/10.1016/j.chaos.2020.110103. -/
theorem_wanted R0_eq_routes_and_diseaseFree_globallyStable (P : Params) (hP : Admissible P) :
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
        P.newInfectionMatrix P.transitionMatrix =
      P.Λ / (P.ω * P.T₁) *
        (P.β * (P.η * P.X₁ / P.C₁ + P.k₁ * P.γ / P.Y₁ + P.Q₁ / (P.Y₁ * P.C₁)) +
          P.β₁ * (P.m₁ * P.X₁ / (P.τ₁ * P.C₁) + P.m₂ * P.k₁ * P.γ / (P.τ₁ * P.Y₁) +
            P.m₂ * P.Q₁ / (P.τ₁ * P.Y₁ * P.C₁))) ∧
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
        P.newInfectionMatrix P.transitionMatrix = P.R_A + P.R_I + P.R_Ae + P.R_Ie ∧
    P.field P.diseaseFree = 0 ∧
    (MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
        P.newInfectionMatrix P.transitionMatrix < 1 →
      (∀ x₀ : Fin 6 → ℝ, P.Feasible x₀ → ∃ x : ℝ → Fin 6 → ℝ,
        x 0 = x₀ ∧ IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0)) ∧
      (∀ x : ℝ → Fin 6 → ℝ, IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) →
        P.Feasible (x 0) → (∀ t, 0 ≤ t → P.Feasible (x t)) ∧
          Tendsto x atTop (𝓝 P.diseaseFree)) ∧
      (∀ e > 0, ∃ δ > 0, ∀ x : ℝ → Fin 6 → ℝ,
        IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) → P.Feasible (x 0) →
          dist (x 0) P.diseaseFree < δ → ∀ t, 0 ≤ t → dist (x t) P.diseaseFree < e))

end WantedExt.Biology.DirectEnvironmentalReproductionWanted
