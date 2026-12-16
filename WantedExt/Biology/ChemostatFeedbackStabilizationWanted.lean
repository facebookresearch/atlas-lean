/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Chemostat
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.EMetricSpace.Lipschitz

@[expose] public section

open Filter Set
open scoped Topology

namespace WantedExt.Biology.ChemostatFeedbackStabilizationWanted

/-- Biomass is positive and substrate lies strictly between zero and the feed concentration. -/
def stateSpace (Sin : ℝ) : Set (Fin 2 → ℝ) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ x 1 < Sin}

/-- The dilution feedback at a state with biomass `X = x 0` and substrate `S = x 1`: the dilution
`D(X, S) = Dstar μ(S) X / (μ(Sstar) Xstar)`, plus
`δ b μ(Sstar)^(-(1 + α)) |μ(S) - μ(Sstar)|^(1 + α)` when `S ≤ Sstar`. Karafyllis, Loko, Krstić and
Chaillet give this law as their equation (10), for `δ > 0`, `α ∈ [0, 1)`, `b ≥ 0` and an
equilibrium (2) with `Dstar > 0`. -/
noncomputable def feedback (μ : ℝ → ℝ) (b Dstar Xstar Sstar δ α : ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  Dstar * μ (x 1) * x 0 / (μ Sstar * Xstar) +
    δ * b / Real.rpow (μ Sstar) (1 + α) *
      Real.rpow |μ (x 1) - μ Sstar| (1 + α) * (if x 1 ≤ Sstar then 1 else 0)

/-- The existing chemostat field with growth `p₀ μ`, yield `p₀`, feedback dilution,
and biomass mortality `b X`. -/
noncomputable def closedLoopField (μ : ℝ → ℝ) (p₀ b Sin Dstar Xstar Sstar δ α : ℝ)
    (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  Domains.Biology.Dynamics.Chemostat.vectorField (fun S ↦ p₀ * μ S)
    (feedback μ b Dstar Xstar Sstar δ α x) Sin p₀ x - ![b * x 0, 0]

/-- **Global feedback stabilization of the chemostat with mortality.** For `p₀ > 0`, a
mortality rate `b ≥ 0` and bounded `C¹` growth on `[0, ∞)`, zero at zero and positive on
`(0, ∞)`, fix a target dilution `Dstar > 0` and an equilibrium `(Xstar, Sstar)` at that
dilution, with `Xstar > 0` and `0 < Sstar < Sin`. Assume `p₀ μ(S) > b` throughout
`[Sstar, Sin]`. For every `δ > 0` and `0 ≤ α < 1`, `feedback` is positive and locally Lipschitz
on `stateSpace Sin`, and globally asymptotically stabilizes the target for the balances
`X' = (p₀ μ(S) - b - D) X`, `S' = D (Sin - S) - μ(S) X`.

Global asymptotic stability includes the equilibrium identities, existence and uniqueness
of forward solutions from every admissible initial state, invariance on every finite forward
interval, Lyapunov stability, and attraction of every forward solution. If `α > 0`, the
equilibrium is locally exponentially stable, with uniform constants in the maximum norm
on `Fin 2 → ℝ`. For `b = 0` the controller is `p₀ μ(S) X / Xstar`, and for `p₀ = 1`
it is `μ(S) X / Xstar`. No monotonicity of `μ` is assumed.

Sources: I. Karafyllis, E. Loko, M. Krstić and A. Chaillet,
"Global stabilisation of chemostats with nonzero mortality and substrate dynamics",
International Journal of Control 99 (2026), 3122–3142,
https://doi.org/10.1080/00207179.2026.2713102;
"Global Stabilization of Chemostats with Nonzero Mortality and Substrate Dynamics",
arXiv:2502.09310 (2025), Section 2, assumption (A) and Theorem 1, and Section 5.1,
https://doi.org/10.48550/arXiv.2502.09310. -/
theorem_wanted global_feedback_stabilization (μ : ℝ → ℝ)
    (p₀ b Sin Dstar Xstar Sstar : ℝ)
    (hp₀ : 0 < p₀) (hb : 0 ≤ b)
    (hμbounded : Bornology.IsBounded (μ '' Ici 0))
    (hμsmooth : ContDiffOn ℝ 1 μ (Ici 0))
    (hμzero : μ 0 = 0) (hμpos : ∀ S : ℝ, 0 < S → 0 < μ S)
    (hDstar : 0 < Dstar) (hXstar : 0 < Xstar)
    (hSstar : 0 < Sstar) (hSstarSin : Sstar < Sin)
    (hbalance : p₀ * μ Sstar = b + Dstar)
    (hbiomass : Xstar = Dstar * (Sin - Sstar) / μ Sstar)
    (hA : ∀ S ∈ Icc Sstar Sin, b < p₀ * μ S)
    (δ α : ℝ) (hδ : 0 < δ) (hαnonneg : 0 ≤ α) (hαlt : α < 1) :
    let D := feedback μ b Dstar Xstar Sstar δ α
    let F := closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α
    let e : Fin 2 → ℝ := ![Xstar, Sstar]
    let Ω := stateSpace Sin
    (∀ x : Fin 2 → ℝ,
      F x 0 = (p₀ * μ (x 1) - b - D x) * x 0 ∧
      F x 1 = D x * (Sin - x 1) - μ (x 1) * x 0) ∧
    (∀ x ∈ Ω, 0 < D x) ∧ LocallyLipschitzOn Ω D ∧
    (e ∈ Ω ∧ D e = Dstar ∧ F e = 0) ∧
    (∀ x₀ ∈ Ω, ∃ x : ℝ → Fin 2 → ℝ,
      x 0 = x₀ ∧ IsIntegralCurveOn x (fun _ ↦ F) (Ici 0) ∧
      (∀ t ∈ Ici 0, x t ∈ Ω) ∧
      ∀ y : ℝ → Fin 2 → ℝ, y 0 = x₀ →
        IsIntegralCurveOn y (fun _ ↦ F) (Ici 0) → ∀ t ∈ Ici 0, y t = x t) ∧
    (∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin 2 → ℝ,
      IsIntegralCurveOn x (fun _ ↦ F) (Icc 0 T) → x 0 ∈ Ω →
        ∀ t ∈ Icc 0 T, x t ∈ Ω) ∧
    (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin 2 → ℝ,
        IsIntegralCurveOn x (fun _ ↦ F) (Icc 0 T) → x 0 ∈ Ω →
        ‖x 0 - e‖ < η → ∀ t ∈ Icc 0 T, ‖x t - e‖ < ε) ∧
    (∀ x : ℝ → Fin 2 → ℝ,
      IsIntegralCurveOn x (fun _ ↦ F) (Ici 0) → x 0 ∈ Ω → Tendsto x atTop (𝓝 e)) ∧
    (0 < α → ∃ C rate r : ℝ, 0 < C ∧ 0 < rate ∧ 0 < r ∧
      ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin 2 → ℝ,
        IsIntegralCurveOn x (fun _ ↦ F) (Icc 0 T) → x 0 ∈ Ω →
        ‖x 0 - e‖ < r → ∀ t ∈ Icc 0 T,
          ‖x t - e‖ ≤ C * Real.exp (-rate * t) * ‖x 0 - e‖) ∧
    (b = 0 → ∀ x ∈ Ω, D x = p₀ * μ (x 1) * x 0 / Xstar) ∧
    (b = 0 → p₀ = 1 → ∀ x ∈ Ω, D x = μ (x 1) * x 0 / Xstar)

end WantedExt.Biology.ChemostatFeedbackStabilizationWanted
