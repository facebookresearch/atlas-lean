/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.EnvironmentalRoutes
public import MathlibExt.Dynamics.LaSalle
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace WantedExt.Biology.DirectEnvironmentalReproductionWanted

open Filter Topology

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
