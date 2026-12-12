/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Analysis.ODE.LaSalle
public import MathlibExt.Analysis.ODE.LocalExponentialStability

/-!
# Equilibria and backward bifurcation in an SIRS model with secondary infections

Kaklamanos, Pugliese, Sensi and Sottile split a closed population of mass one into totally
susceptible `S`, primary infected `I`, temporarily immune `T`, partially susceptible `P`,
secondary infected `Y`, and fully immune `R = 1 - S - I - T - P - Y`. The reduced state below
is `(S, I, T, P, Y)`. All rates are positive. The two slow loss rates are both `δ ε`.

The source's Theorem 5 has an inconsistent printed display (9). The small-`δ` threshold below is
the condition obtained in its Appendix A, displays (45) and (47): with
`Q = γ₂ / (γ₁ α ν)`, it is
`R₀ > Q (1 - 2 ν Q) + 2 Q √(ν - ν Q (1 - ν Q))`.

Source: P. Kaklamanos, A. Pugliese, M. Sensi and S. Sottile, *A Geometric Analysis of the SIRS
Model with Secondary Infections*, SIAM J. Appl. Math. 84 (2024), 661–686,
<https://doi.org/10.1137/23m1565632>; preprint arXiv:2304.03793, Section 2, Propositions 1–2,
Lemma 3, Theorems 4–5 and Appendix A, displays (44)–(47).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators Matrix

namespace WantedExt.Biology.Epidemiology.SIRSSecondaryInfectionsWanted

open MathlibExt.Analysis.ODE (IsForwardInvariant IsForwardSolution IsLyapunovStable)
open MathlibExt.Biology.Epidemiology

/-- The reduced state `(S, I, T, P, Y)` of the model. -/
abbrev State := Fin 5 → ℝ

/-- Parameters of the SIRS model with secondary infections. -/
structure Params where
  β : ℝ
  α : ℝ
  ν : ℝ
  γ₁ : ℝ
  γ₂ : ℝ
  ε : ℝ
  δ : ℝ

/-- All seven model parameters are strictly positive. -/
def Params.Admissible (p : Params) : Prop :=
  0 < p.β ∧ 0 < p.α ∧ 0 < p.ν ∧ 0 < p.γ₁ ∧ 0 < p.γ₂ ∧ 0 < p.ε ∧ 0 < p.δ

/-- Replace the slow-scale ratio `δ`, keeping every other parameter fixed. -/
def Params.withDelta (p : Params) (d : ℝ) : Params := { p with δ := d }

/-- The vector field of system (3) on `(S, I, T, P, Y)`. -/
def Params.field (p : Params) (x : State) : State :=
  ![-p.β * x 0 * (x 1 + p.α * x 4) + p.δ * p.ε * x 3,
    p.β * x 0 * (x 1 + p.α * x 4) - p.γ₁ * x 1,
    p.γ₁ * x 1 - p.ε * x 2,
    p.δ * p.ε + p.ε * x 2 * (1 - p.δ) -
      p.ν * p.β * x 3 * (x 1 + p.α * x 4) -
      p.δ * p.ε * (x 0 + x 1 + 2 * x 3 + x 4),
    p.ν * p.β * x 3 * (x 1 + p.α * x 4) - p.γ₂ * x 4]

/-- The biological simplex `Δ`: nonnegative reduced compartments whose sum is at most one. -/
def feasible : Set State := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- The biological simplex is forward invariant: a global forward solution exists through every
point of the simplex and stays there, and every other global forward solution starting there also
stays there. -/
def Params.IsBiologicallyForwardInvariant (p : Params) : Prop :=
  IsForwardInvariant p.field feasible ∧
    ∀ x : ℝ → State, IsForwardSolution p.field x → x 0 ∈ feasible →
      ∀ t, 0 ≤ t → x t ∈ feasible

/-- The disease-free equilibrium `(1, 0, 0, 0, 0)`. -/
def dfe : State := ![1, 0, 0, 0, 0]

/-- The new-infection Jacobian on infected coordinates `(I, Y)` at the DFE. -/
def Params.nextGenerationF (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.β, p.β * p.α; 0, 0]

/-- The transition Jacobian on infected coordinates `(I, Y)` at the DFE. -/
def Params.nextGenerationV (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.γ₁, 0; 0, p.γ₂]

/-- The spectral next-generation reproduction number `ρ(F V⁻¹)`. -/
noncomputable def Params.r0Spec (p : Params) : ℝ :=
  NextGenerationMatrix.R0 p.nextGenerationF p.nextGenerationV

/-- The closed form `R₀ = β / γ₁`. -/
noncomputable def Params.R0 (p : Params) : ℝ := p.β / p.γ₁

/-- `Q = γ₂ / (γ₁ α ν)`, used in the Appendix A endemic-equilibrium conditions. -/
noncomputable def Params.Q (p : Params) : ℝ := p.γ₂ / (p.γ₁ * p.α * p.ν)

/-- The corrected lower threshold for `R₀` in Appendix A, displays (45) and (47). -/
noncomputable def Params.backwardThreshold (p : Params) : ℝ :=
  p.Q * (1 - 2 * p.ν * p.Q) +
    2 * p.Q * √(p.ν - p.ν * p.Q * (1 - p.ν * p.Q))

/-- A positive endemic equilibrium: all six population compartments, including the eliminated
`R`, are strictly positive. -/
def Params.IsEndemicEquilibrium (p : Params) (x : State) : Prop :=
  p.field x = 0 ∧ (∀ i, 0 < x i) ∧ ∑ i, x i < 1

/-- Exactly two positive endemic equilibria. -/
def Params.HasExactlyTwoEndemicEquilibria (p : Params) : Prop :=
  ∃ x y : State, x ≠ y ∧ {z | p.IsEndemicEquilibrium z} = {x, y}

/-- No positive endemic equilibrium. -/
def Params.HasNoEndemicEquilibrium (p : Params) : Prop :=
  ¬ ∃ x : State, p.IsEndemicEquilibrium x

/-- Local attractivity for all forward solutions in the ambient state space. -/
def IsLocallyAttractive (f : State → State) (e : State) : Prop :=
  ∃ r > 0, ∀ x : ℝ → State, IsForwardSolution f x → ‖x 0 - e‖ < r →
    Tendsto x atTop (𝓝 e)

/-- Local asymptotic stability: equilibrium, Lyapunov stability and local attractivity. -/
def IsLocallyAsymptoticallyStable (f : State → State) (e : State) : Prop :=
  f e = 0 ∧ IsLyapunovStable f e ∧ IsLocallyAttractive f e

/-- Global exponential stability relative to initial states in `D`. Forward-solution existence in
`D` is supplied separately by `IsForwardInvariant`. -/
def IsGloballyExponentiallyStableOn (f : State → State) (e : State) (D : Set State) : Prop :=
  f e = 0 ∧ e ∈ D ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ x : ℝ → State, IsForwardSolution f x → x 0 ∈ D → ∀ t, 0 ≤ t →
      ‖x t - e‖ ≤ C * Real.exp (-(c * t)) * ‖x 0 - e‖

/-- **Equilibria and backward bifurcation of the SIRS model with secondary infections.** For
positive parameters:

1. the biological simplex is forward invariant;
2. the next-generation spectral radius is `R₀ = β / γ₁`; the DFE is locally asymptotically stable
   for `R₀ < 1` and unstable for `R₀ > 1`;
3. if `γ₁ ≤ γ₂`, `R₀ < 1` and `α ν < 1 / R₀`, the DFE is globally exponentially stable on the
   simplex;
4. for `R₀ > 1` there is exactly one positive endemic equilibrium;
5. for `R₀ < 1`, keeping all parameters but `δ` fixed, `Q < 1` and
   `backwardThreshold < R₀` give exactly two positive endemic equilibria for every sufficiently
   small `δ > 0`; reversing either strict inequality gives none for every sufficiently small
   `δ > 0`.

The final threshold follows Appendix A (45), (47), not the inconsistent printed display (9) of
Theorem 5. -/
theorem_wanted equilibria_and_backward_bifurcation (p : Params) (hp : p.Admissible) :
    p.IsBiologicallyForwardInvariant ∧
    p.r0Spec = p.R0 ∧
    (p.R0 < 1 → IsLocallyAsymptoticallyStable p.field dfe) ∧
    (1 < p.R0 → ¬ IsLyapunovStable p.field dfe) ∧
    (p.γ₁ ≤ p.γ₂ → p.R0 < 1 → p.α * p.ν < 1 / p.R0 →
      IsGloballyExponentiallyStableOn p.field dfe feasible) ∧
    (1 < p.R0 → ∃! x : State, p.IsEndemicEquilibrium x) ∧
    (p.R0 < 1 →
      ((p.Q < 1 ∧ p.backwardThreshold < p.R0) →
        ∃ δ₀ > 0, ∀ d, 0 < d → d < δ₀ →
          (p.withDelta d).HasExactlyTwoEndemicEquilibria) ∧
      ((1 < p.Q ∨ p.R0 < p.backwardThreshold) →
        ∃ δ₀ > 0, ∀ d, 0 < d → d < δ₀ →
          (p.withDelta d).HasNoEndemicEquilibrium))

end WantedExt.Biology.Epidemiology.SIRSSecondaryInfectionsWanted
