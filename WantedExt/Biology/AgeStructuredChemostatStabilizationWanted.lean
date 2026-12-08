/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

@[expose] public section

open Filter Set
open scoped Topology

namespace WantedExt.Biology.AgeStructuredChemostatStabilizationWanted

/-- Feed activity and birth activity are positive and substrate lies strictly between zero and
the feed concentration: `(0, ∞)² × (0, Sin)`. -/
def stateSpace (Sin : ℝ) : Set (Fin 3 → ℝ) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 2 < Sin}

/-- The dilution feedback at a state with feed activity `X = x 0` and substrate `S = x 2`:
`D(X, S) = Dstar μ(S) X / (μ(Sstar) Xstar)`, plus
`δ μ(Sstar)^(-(1 + α)) |μ(S) - μ(Sstar)|^(1 + α)` when `S ≤ Sstar`. Karafyllis, Loko, Krstić
and Chaillet give this law in their Theorem 3, for `δ > 0`, `α ∈ [0, 1)` and an equilibrium
with `Dstar > 0`; unlike the non-age-structured law it has no factor of `b` in the correction
term, and it does not use the birth activity `Y = x 1`. -/
noncomputable def feedback (μ : ℝ → ℝ) (Dstar Xstar Sstar δ α : ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  Dstar * μ (x 2) * x 0 / (μ Sstar * Xstar) +
    δ / Real.rpow (μ Sstar) (1 + α) *
      Real.rpow |μ (x 2) - μ Sstar| (1 + α) * (if x 2 ≤ Sstar then 1 else 0)

/-- The closed lumped age-structured chemostat field with growth `μ`, parameters `p₀, q₀, b, γ`
and feedback dilution: `X' = q₀ μ(S) Y - (b + D) X`,
`Y' = p₀ μ(S) Y + γ X - (b + D) Y`, `S' = D (Sin - S) - μ(S) X`. Under assumption (B) these
are the moment equations of the age-structured model for the feed activity `X` and the birth
activity `Y`. -/
noncomputable def closedLoopField (μ : ℝ → ℝ) (p₀ q₀ b γ Sin Dstar Xstar Sstar δ α : ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let D := feedback μ Dstar Xstar Sstar δ α x
  ![q₀ * μ (x 2) * x 1 - (b + D) * x 0,
    p₀ * μ (x 2) * x 1 + γ * x 0 - (b + D) * x 1,
    D * (Sin - x 2) - μ (x 2) * x 0]

/-- Feed activity moment `X(t) = ∫₀^∞ q(a) f(t, a) da` of a cell density `f` with weight `q`. -/
noncomputable def feedActivity (q : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Ici (0:ℝ), q a * f t a

/-- Birth activity moment `Y(t) = ∫₀^∞ k(a) f(t, a) da` of a cell density `f` with weight `k`. -/
noncomputable def birthActivity (k : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Ici (0:ℝ), k a * f t a

/-- **Global feedback stabilization of the age-structured chemostat.** For `p₀, q₀ > 0`, a
mortality rate `b ≥ 0`, a coupling rate `γ ≥ 0` and bounded `C¹` age profiles `β, k, q` on
`[0, ∞)`, nonnegative with `β ≤ b` and satisfying assumption (B),
`q(a) = q₀ exp(∫₀ᵃ β - b a)` and `k(a) = (p₀ + γ q₀ a) exp(∫₀ᵃ β - b a)`, together with
bounded `C¹` growth `μ` on `[0, ∞)`, zero at zero and positive on `(0, ∞)`, the feed activity
`X` and birth activity `Y` — the integral moments `feedActivity` and `birthActivity` — obey
the closed lumped system above. Fix a target dilution `Dstar > 0` and an equilibrium
`(Xstar, Ystar, Sstar)` at that dilution, with `Xstar > 0`, `Ystar > 0` and
`0 < Sstar < Sin`, satisfying `μ(Sstar) = (b + Dstar)² / (p₀ (b + Dstar) + γ q₀)` and the
substrate and feed-activity steady-state balances. Let `lam = 1 - p₀ μ(Sstar) / (b + Dstar) ∈
[0, 1)`. Assume (C): for some `φ > 1`, the source's inequality (30) holds throughout
`[Sstar, Sin]`. For every `δ > 0` and `0 ≤ α < 1`, `feedback` is positive and locally
Lipschitz on `stateSpace Sin`, independent of the birth activity `Y`, and globally
asymptotically stabilizes the target.

The moment-reduction clause states that every classical solution `(f, S)` of the
age-structured model with dilution `Dfun` — satisfying the transport equation
`∂t f + ∂a f = -(β + Dfun) f`, the birth boundary condition `f(t, 0) = μ(S) Y`, the substrate
balance with `X` in place of `∫ q f`, positive dilution, integrable moments and their time
and age derivatives, differentiation under the integral sign (as supplied by
`hasDerivAt_integral_of_dominated_loc_of_deriv_le` under domination), and the washout decays
`f`, `q f` and `k f → 0` as `a → ∞` — has moments satisfying the lumped equations
`X' = q₀ μ(S) Y - (b + D) X` and `Y' = p₀ μ(S) Y + γ X - (b + D) Y` together with the
substrate equation, matching `closedLoopField` under the feedback dilution.

Global asymptotic stability includes the equilibrium identities, existence and uniqueness
of forward solutions from every admissible initial state, invariance on every finite forward
interval, Lyapunov stability, and attraction of every forward solution. If `α > 0` and
`lam > 0`, the equilibrium is locally exponentially stable, with uniform constants in the
maximum norm on `Fin 3 → ℝ`. When `γ = 0`, so `lam = 0`, assumption (C) is equivalent to
`p₀ μ(S) > b` throughout `[Sstar, Sin]`. No monotonicity of `μ` is assumed.

Sources: I. Karafyllis, E. Loko, M. Krstić and A. Chaillet,
"Global stabilisation of chemostats with nonzero mortality and substrate dynamics",
International Journal of Control 99 (2026), 3122–3142,
https://doi.org/10.1080/00207179.2026.2713102;
"Global Stabilization of Chemostats with Nonzero Mortality and Substrate Dynamics",
arXiv:2502.09310 (2025), Section 3, assumptions (B) and (C) and Theorem 3, and Section 5.3,
https://doi.org/10.48550/arXiv.2502.09310. -/
theorem_wanted global_feedback_stabilization (μ β k q : ℝ → ℝ)
    (p₀ q₀ b γ Sin Dstar Xstar Ystar Sstar lam φ : ℝ)
    (hp₀ : 0 < p₀) (hq₀ : 0 < q₀) (hb : 0 ≤ b) (hγ : 0 ≤ γ)
    (hμbounded : Bornology.IsBounded (μ '' Ici 0))
    (hμsmooth : ContDiffOn ℝ 1 μ (Ici 0))
    (hμzero : μ 0 = 0) (hμpos : ∀ S : ℝ, 0 < S → 0 < μ S)
    (hβbounded : Bornology.IsBounded (β '' Ici 0))
    (hβsmooth : ContDiffOn ℝ 1 β (Ici 0))
    (hβnonneg : ∀ a ∈ Ici 0, 0 ≤ β a)
    (hkbounded : Bornology.IsBounded (k '' Ici 0))
    (hksmooth : ContDiffOn ℝ 1 k (Ici 0))
    (hknonneg : ∀ a ∈ Ici 0, 0 ≤ k a)
    (hqbounded : Bornology.IsBounded (q '' Ici 0))
    (hqsmooth : ContDiffOn ℝ 1 q (Ici 0))
    (hqnonneg : ∀ a ∈ Ici 0, 0 ≤ q a)
    (hβle : ∀ a ∈ Ici 0, β a ≤ b)
    (hBq : ∀ a ∈ Ici 0, q a = q₀ * Real.exp ((∫ s in (0:ℝ)..a, β s) - b * a))
    (hBk : ∀ a ∈ Ici 0,
      k a = (p₀ + γ * q₀ * a) * Real.exp ((∫ s in (0:ℝ)..a, β s) - b * a))
    (hDstar : 0 < Dstar) (hXstar : 0 < Xstar) (hYstar : 0 < Ystar)
    (hSstar : 0 < Sstar) (hSstarSin : Sstar < Sin)
    (hμSstar : μ Sstar = (b + Dstar)^2 / (p₀ * (b + Dstar) + γ * q₀))
    (hSbalance : Dstar * (Sin - Sstar) = μ Sstar * Xstar)
    (hXbalance : q₀ * μ Sstar * Ystar = (b + Dstar) * Xstar)
    (hlam : lam = 1 - p₀ * μ Sstar / (b + Dstar))
    (hφ : 1 < φ)
    (hC : ∀ S ∈ Icc Sstar Sin,
      (b - lam * (b + Dstar) / 2) * (μ Sstar / μ S - 1) +
        (1 + lam) * lam^2 * φ * (b + Dstar)^2 / (4 * Dstar) *
          (μ Sstar / μ S - 1)^2 <
        Dstar * (1 - 1 / (4 * (1 + lam) * φ)))
    (δ α : ℝ) (hδ : 0 < δ) (hαnonneg : 0 ≤ α) (hαlt : α < 1) :
    let D := feedback μ Dstar Xstar Sstar δ α
    let F := closedLoopField μ p₀ q₀ b γ Sin Dstar Xstar Sstar δ α
    let e : Fin 3 → ℝ := ![Xstar, Ystar, Sstar]
    let Ω := stateSpace Sin
    (∀ x : Fin 3 → ℝ,
      F x 0 = q₀ * μ (x 2) * x 1 - (b + D x) * x 0 ∧
      F x 1 = p₀ * μ (x 2) * x 1 + γ * x 0 - (b + D x) * x 1 ∧
      F x 2 = D x * (Sin - x 2) - μ (x 2) * x 0) ∧
    (∀ f : ℝ → ℝ → ℝ, ∀ S Dfun : ℝ → ℝ,
      (∀ t ∈ Ici (0:ℝ),
        (∀ a ∈ Ici (0:ℝ),
          DifferentiableAt ℝ (fun t' ↦ f t' a) t ∧
          DifferentiableAt ℝ (f t) a ∧
          deriv (fun t' ↦ f t' a) t + deriv (f t) a =
            -(β a + Dfun t) * f t a) ∧
        f t 0 = μ (S t) * birthActivity k f t ∧
        HasDerivAt S (Dfun t * (Sin - S t) - μ (S t) * feedActivity q f t) t ∧
        0 < Dfun t ∧
        MeasureTheory.IntegrableOn (fun a ↦ q a * f t a) (Ici (0:ℝ)) ∧
        MeasureTheory.IntegrableOn (fun a ↦ k a * f t a) (Ici (0:ℝ)) ∧
        MeasureTheory.IntegrableOn
          (fun a ↦ q a * deriv (fun t' ↦ f t' a) t) (Ici (0:ℝ)) ∧
        MeasureTheory.IntegrableOn
          (fun a ↦ k a * deriv (fun t' ↦ f t' a) t) (Ici (0:ℝ)) ∧
        MeasureTheory.IntegrableOn (fun a ↦ q a * deriv (f t) a) (Ici (0:ℝ)) ∧
        MeasureTheory.IntegrableOn (fun a ↦ k a * deriv (f t) a) (Ici (0:ℝ)) ∧
        HasDerivAt (feedActivity q f)
          (∫ a in Ici (0:ℝ), q a * deriv (fun t' ↦ f t' a) t) t ∧
        HasDerivAt (birthActivity k f)
          (∫ a in Ici (0:ℝ), k a * deriv (fun t' ↦ f t' a) t) t ∧
        Tendsto (f t) atTop (𝓝 0) ∧
        Tendsto (fun a ↦ q a * f t a) atTop (𝓝 0) ∧
        Tendsto (fun a ↦ k a * f t a) atTop (𝓝 0)) →
      ∀ t ∈ Ici (0:ℝ),
        HasDerivAt (feedActivity q f)
          (q₀ * μ (S t) * birthActivity k f t -
            (b + Dfun t) * feedActivity q f t) t ∧
        HasDerivAt (birthActivity k f)
          (p₀ * μ (S t) * birthActivity k f t + γ * feedActivity q f t -
            (b + Dfun t) * birthActivity k f t) t ∧
        HasDerivAt S
          (Dfun t * (Sin - S t) - μ (S t) * feedActivity q f t) t) ∧
    (∀ x ∈ Ω, 0 < D x) ∧ LocallyLipschitzOn Ω D ∧
    (0 ≤ lam ∧ lam < 1) ∧
    (e ∈ Ω ∧ D e = Dstar ∧ F e = 0) ∧
    (∀ x₀ ∈ Ω, ∃ x : ℝ → Fin 3 → ℝ,
      x 0 = x₀ ∧ IsIntegralCurveOn x (fun _ ↦ F) (Ici 0) ∧
      (∀ t ∈ Ici 0, x t ∈ Ω) ∧
      ∀ y : ℝ → Fin 3 → ℝ, y 0 = x₀ →
        IsIntegralCurveOn y (fun _ ↦ F) (Ici 0) → ∀ t ∈ Ici 0, y t = x t) ∧
    (∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin 3 → ℝ,
      IsIntegralCurveOn x (fun _ ↦ F) (Icc 0 T) → x 0 ∈ Ω →
        ∀ t ∈ Icc 0 T, x t ∈ Ω) ∧
    (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin 3 → ℝ,
        IsIntegralCurveOn x (fun _ ↦ F) (Icc 0 T) → x 0 ∈ Ω →
        ‖x 0 - e‖ < η → ∀ t ∈ Icc 0 T, ‖x t - e‖ < ε) ∧
    (∀ x : ℝ → Fin 3 → ℝ,
      IsIntegralCurveOn x (fun _ ↦ F) (Ici 0) → x 0 ∈ Ω → Tendsto x atTop (𝓝 e)) ∧
    (0 < α → 0 < lam → ∃ C rate r : ℝ, 0 < C ∧ 0 < rate ∧ 0 < r ∧
      ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin 3 → ℝ,
        IsIntegralCurveOn x (fun _ ↦ F) (Icc 0 T) → x 0 ∈ Ω →
        ‖x 0 - e‖ < r → ∀ t ∈ Icc 0 T,
          ‖x t - e‖ ≤ C * Real.exp (-rate * t) * ‖x 0 - e‖) ∧
    (∀ x x' : Fin 3 → ℝ, x 0 = x' 0 → x 2 = x' 2 → D x = D x')

end WantedExt.Biology.AgeStructuredChemostatStabilizationWanted
