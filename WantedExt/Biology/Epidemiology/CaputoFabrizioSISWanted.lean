/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.CaputoFabrizioSIS
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mixed-order Caputo–Fabrizio SIS reduction, stability, and population monotonicity

This module states the complete target for the mixed-order Caputo–Fabrizio SIS model: reduction of
the differentiated system to one scalar equation, its equilibria and global limits, monotonicity of
the total population, and recovery of the fractional order from the limiting population.

## Reference

C. Balzotti, M. D'Ovidio, A. C. Lai and P. Loreti, "Effects of Fractional Derivatives with Different
Orders in SIS Epidemic Models", Computation 9 (2021), 89, Section 3.1,
https://doi.org/10.3390/computation9080089.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.Epidemiology.CaputoFabrizioSISWanted

open Filter MeasureTheory Set
open scoped Interval Topology
open Domains.Biology.Epidemiology.CaputoFabrizioSIS

/-- Parameters and initial state of the mixed-order Caputo–Fabrizio SIS model.  The field `m` is the
fixed value `M(α)` of the source's scaling function. -/
structure Params where
  /-- Fractional order of the susceptible compartment. -/
  α : ℝ
  /-- Scaling factor `M(α)`. -/
  m : ℝ
  /-- Transmission rate. -/
  β : ℝ
  /-- Recovery rate. -/
  γ : ℝ
  /-- Initial susceptible population. -/
  S₀ : ℝ
  /-- Initial infected population. -/
  I₀ : ℝ

namespace Params

/-- Parameter assumptions of Section 3.1: `0 ≤ α < 1`, positive rates and scaling, `M(α) ≥ α`,
`γ < α / (1 - α)`, and a nonzero nonnegative initial population. -/
def Valid (P : Params) : Prop :=
  0 ≤ P.α ∧ P.α < 1 ∧ 0 < P.m ∧ P.α ≤ P.m ∧ 0 < P.β ∧ 0 < P.γ ∧
    P.γ < P.α / (1 - P.α) ∧ 0 ≤ P.S₀ ∧ 0 ≤ P.I₀ ∧ 0 < P.S₀ + P.I₀

/-- The conserved level `Pα(S₀,I₀)` from Theorem 2. -/
def conservedLevel (P : Params) : ℝ :=
  conservedQuantity P.α P.m P.β P.γ P.S₀ P.I₀

/-- The coefficient `Bα` in the explicit nonnegative root of the conservation law. -/
def B (P : Params) : ℝ :=
  (P.α + P.m + (1 - P.α) * (P.β - P.γ)) / 2

/-- The coefficient `Cα = M(α)(α - (1 - α)γ)`. -/
def C (P : Params) : ℝ :=
  P.m * (P.α - (1 - P.α) * P.γ)

/-- The nonnegative root `gα(x)` of the quadratic conservation law in Theorem 2. -/
def g (P : Params) (x : ℝ) : ℝ :=
  (-P.B * x + P.conservedLevel / 2 +
      Real.sqrt ((P.B * x - P.conservedLevel / 2) ^ 2 - P.C * x ^ 2 +
        P.m * P.conservedLevel * x)) / P.m

/-- The infected component `F(S,I) I` of the first-order system. -/
def infectedField (P : Params) (S I : ℝ) : ℝ :=
  Domains.Biology.Epidemiology.CaputoFabrizioSIS.infectedField P.β P.γ S I

/-- The scalar field after substituting `S = gα(I)`. -/
def reducedField (P : Params) (x : ℝ) : ℝ :=
  (P.β - P.γ - P.β * x / (P.g x + x)) * x

/-- The positive-equilibrium formula `Eα`; it is positive exactly when `β / γ > 1`. -/
def endemicInfected (P : Params) : ℝ :=
  Domains.Biology.Epidemiology.CaputoFabrizioSIS.endemicInfected
    P.α P.m P.β P.γ P.conservedLevel

/-- The susceptible coordinate paired with `Eα`. -/
def endemicSusceptible (P : Params) : ℝ :=
  Domains.Biology.Epidemiology.CaputoFabrizioSIS.endemicSusceptible
    P.α P.m P.β P.γ P.conservedLevel

/-- The long-run total population in the supercritical case. -/
def endemicTotal (P : Params) : ℝ :=
  P.β / (P.β - P.γ) * P.endemicInfected

/-- The Caputo–Fabrizio derivative with lower terminal `0`, using the right derivative at the
initial endpoint. -/
def cfDeriv (P : Params) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  P.m / (1 - P.α) *
    ∫ τ in 0..t, derivWithin u (Ici 0) τ * Real.exp (-(P.α / (1 - P.α)) * (t - τ))

/-- Nonnegative solutions of the differentiated first-order system (18), with the source's initial
conditions and derivatives taken within the forward-time domain `[0, ∞)`. -/
def IsFirstOrderSolution (P : Params) (S I : ℝ → ℝ) : Prop :=
  S 0 = P.S₀ ∧ I 0 = P.I₀ ∧
    ∀ t, 0 ≤ t →
      0 ≤ S t ∧ 0 ≤ I t ∧
      HasDerivWithinAt I (P.infectedField (S t) (I t)) (Ici 0) t ∧
      DifferentiableWithinAt ℝ S (Ici 0) t ∧
      DifferentiableWithinAt ℝ (fun s => P.infectedField (S s) (I s)) (Ici 0) t ∧
      P.m * derivWithin S (Ici 0) t =
        -(1 - P.α) * derivWithin (fun s => P.infectedField (S s) (I s)) (Ici 0) t -
          P.α * P.infectedField (S t) (I t)

/-- The reduced formulation: `S = gα(I)` and `I' = reducedField(I)`, with the same initial and
nonnegativity conditions and the derivative taken within forward time. -/
def IsReducedSolution (P : Params) (S I : ℝ → ℝ) : Prop :=
  S 0 = P.S₀ ∧ I 0 = P.I₀ ∧
    ∀ t, 0 ≤ t →
      0 ≤ S t ∧ 0 ≤ I t ∧ S t = P.g (I t) ∧
        HasDerivWithinAt I (P.reducedField (I t)) (Ici 0) t

/-- Nonnegative solutions of the original Caputo–Fabrizio SIS system (12), on the forward-time
domain `[0, ∞)`. -/
def IsCaputoFabrizioSolution (P : Params) (S I : ℝ → ℝ) : Prop :=
  S 0 = P.S₀ ∧ I 0 = P.I₀ ∧
    ∀ t, 0 ≤ t →
      0 ≤ S t ∧ 0 ≤ I t ∧ P.cfDeriv S t = -P.infectedField (S t) (I t) ∧
        HasDerivWithinAt I (P.infectedField (S t) (I t)) (Ici 0) t

/-- The total population along a trajectory. -/
def total (S I : ℝ → ℝ) (t : ℝ) : ℝ := S t + I t

/-- The fractional order recovered from a supercritical limiting population when `M ≡ 1`.
The `β² I₀ S₀` term is obtained by solving the limit equation, correcting the source's printed
single factor of `β`. -/
def recoveredOrder (P : Params) (Ninf : ℝ) : ℝ :=
  1 - ((Ninf - (P.S₀ + P.I₀)) * (P.S₀ + P.I₀) * P.β) /
    (P.β ^ 2 * P.I₀ * P.S₀ -
      P.β * (P.S₀ + P.I₀) * (P.I₀ + P.γ * P.I₀ - Ninf) -
      P.γ * (P.S₀ + P.I₀) * Ninf)

/-- **Reduction, equilibria, global stability, population monotonicity, and inverse formula for the
mixed-order Caputo–Fabrizio SIS model.** Under the assumptions of Section 3.1:

* nonnegative first-order solutions are exactly the solutions with `S = gα(I)` of the scalar reduced
  equation, and the first integral equals `Pα` along them;
* the scalar equilibria are `0` and `Eα`; above threshold every solution with `I₀ > 0` converges to
  the endemic equilibrium, while at or below threshold it converges to `(Pα / M(α), 0)`;
* for positive initial data the total population is strictly monotone toward its stated limit, with
  the direction determined by the location of `I₀` relative to `Eα`;
* when `M ≡ 1` and the positive initial state is not already endemic, the limiting total
  population determines `α` by the displayed formula.

Four clauses are derived here rather than credited to the source's printed statements.  A
first-order solution satisfies the original fractional equation exactly when
`F(S₀,I₀) I₀ = 0`, because the residual is the displayed exponential.  The subcritical susceptible
limit is `Pα / M(α)`, not the source's printed `Pα`.  Solving the limiting-population equation puts
`β² I₀ S₀`, not the source's printed `β I₀ S₀`, in the inverse formula's denominator.  Finally, the
inverse statement excludes `I₀ = 0` and `I₀ = Eα`: in either stationary case the total population is
constant and does not identify `α`; the source and page do not state this necessary restriction. -/
theorem_wanted reduction_stability_monotonicity_and_inverse (P : Params) (hP : P.Valid) :
    (∀ Q : Params, Q.α = 1 → Q.m = 1 → 0 ≤ Q.S₀ → 0 ≤ Q.I₀ →
      ∀ x : ℝ, Q.g x = Q.S₀ + Q.I₀ - x) ∧
    (∀ x, 0 ≤ x → (P.reducedField x = 0 ↔ x = 0 ∨ x = P.endemicInfected)) ∧
    (∀ S I : ℝ → ℝ, P.IsFirstOrderSolution S I ↔ P.IsReducedSolution S I) ∧
    ∀ S I : ℝ → ℝ, P.IsFirstOrderSolution S I →
      (∀ t, 0 ≤ t →
        conservedQuantity P.α P.m P.β P.γ (S t) (I t) = P.conservedLevel) ∧
      (∀ t, 0 ≤ t →
        P.cfDeriv S t + P.infectedField (S t) (I t) =
          P.infectedField P.S₀ P.I₀ * Real.exp (-(P.α / (1 - P.α)) * t)) ∧
      (P.IsCaputoFabrizioSolution S I ↔ P.infectedField P.S₀ P.I₀ = 0) ∧
      (1 < P.β / P.γ → 0 < P.I₀ →
        Tendsto I atTop (𝓝 P.endemicInfected) ∧
          Tendsto S atTop (𝓝 P.endemicSusceptible)) ∧
      (P.β / P.γ ≤ 1 →
        Tendsto I atTop (𝓝 0) ∧ Tendsto S atTop (𝓝 (P.conservedLevel / P.m))) ∧
      (0 < P.S₀ → 0 < P.I₀ → 1 < P.β / P.γ → P.I₀ < P.endemicInfected →
        StrictMonoOn (total S I) (Ici 0) ∧ Tendsto (total S I) atTop (𝓝 P.endemicTotal)) ∧
      (0 < P.S₀ → 1 < P.β / P.γ → P.endemicInfected < P.I₀ →
        StrictAntiOn (total S I) (Ici 0) ∧ Tendsto (total S I) atTop (𝓝 P.endemicTotal)) ∧
      (0 < P.S₀ → 0 < P.I₀ → P.β / P.γ ≤ 1 →
        StrictAntiOn (total S I) (Ici 0) ∧
          Tendsto (total S I) atTop (𝓝 (P.conservedLevel / P.m))) ∧
      (0 < P.S₀ → 0 < P.I₀ → P.I₀ ≠ P.endemicInfected →
        P.m = 1 → 1 < P.β / P.γ → ∀ Ninf : ℝ,
          Tendsto (total S I) atTop (𝓝 Ninf) →
            P.α = P.recoveredOrder Ninf ∧
              (P.recoveredOrder Ninf = 1 ↔ Ninf = P.S₀ + P.I₀))

end Params

end WantedExt.Biology.Epidemiology.CaputoFabrizioSISWanted
