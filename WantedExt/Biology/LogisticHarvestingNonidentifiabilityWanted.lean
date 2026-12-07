/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Structural non-identifiability of logistic growth with harvesting

The logistic model with a linear sink (harvesting),
`dC/dt = λC(1 - C/K) - dC` with `C(0) = C₀`, reduces with `Λ = λ - d` and `κ = KΛ/λ`
to the logistic equation `dC/dt = ΛC(1 - C/κ)`, whose explicit solution
(`MathlibExt.Biology.Dynamics.Logistic.logistic`) is
`C(t) = κC₀/(C₀ + (κ - C₀)e^{-Λt})`. Every forward solution of the harvested initial
value problem equals this trajectory. The trajectory sees `(λ, d, K)` only through
`(Λ, κ)`: it is constant on the curves `(μ, μ - Λ, κμ/Λ)`, so `λ, d, K` are not
structurally identifiable from noise-free observations of `C`, while `(Λ, κ)` is
identifiable from three distinct observation times when `C` is not constant. The
long-time behaviour is `C(t) → κ` if `λ > d` and `C(t) → 0` if `λ < d`.

Recorded here: the full proposition as one `theorem_wanted`, with the trajectory
`harvestTraj` defined from the proved logistic solution.

Sources: M. J. Simpson and O. J. Maclaren, "Making predictions using poorly identified
mathematical models", Bull. Math. Biol. (2024), doi:10.1007/s11538-024-01294-0,
PMCID PMC11129983, equations (3)-(5) and Section 2.2.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Logistic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Basic

@[expose] public section

namespace WantedExt.Biology.LogisticHarvestingNonidentifiabilityWanted

open Filter
open scoped Topology
open MathlibExt.Biology.Dynamics.Logistic (logistic)

/-- **Harvested logistic trajectory.** The explicit logistic solution `logistic Λ κ C₀`
(`MathlibExt.Biology.Dynamics.Logistic.logistic`) with `Λ = λ - d` and `κ = KΛ/λ`. For
`λ, d, K, C₀ > 0` with `λ ≠ d`, `logistic_harvesting_nonidentifiable` states (not proved
here) that it is the trajectory of `dC/dt = λC(1 - C/K) - dC`, `C(0) = C₀`; Simpson and
Maclaren (2024), Eq. (3), take `λ, d > 0`. -/
noncomputable def harvestTraj (lam d K C₀ : ℝ) : ℝ → ℝ :=
  logistic (lam - d) (K * (lam - d) / lam) C₀

/-- **Structural non-identifiability of logistic growth with harvesting.** Let `λ, d, K > 0`
with `λ ≠ d`, `C₀ > 0`, `Λ = λ - d` and `κ = KΛ/λ`. Then the harvested vector field is the
logistic vector field of rate `Λ` and capacity `κ`; the trajectory is
`C(t) = κC₀/(C₀ + (κ - C₀)e^{-Λt})` and solves the harvested equation for `t ≥ 0`; every
forward solution with `C(0) = C₀` equals the trajectory; it depends on `(λ, d, K)` only
through `(Λ, κ)`, hence is constant on each curve `{(μ, μ - Λ, κμ/Λ) : μ > max 0 Λ}`
(whose points have positive parameters), so `λ, d, K` are not structurally identifiable
from noise-free observations of `C` on any time set; `(Λ, κ)` is identifiable from
observations at three distinct times `t ≥ 0` when `C` is not constant; and `C(t) → κ` if
`λ > d` while `C(t) → 0` if `λ < d` (correcting the source's printed `C(t) → K`: its
solution (5) tends to `κ = K(λ - d)/λ < K`).

Observation times are stated for `t ≥ 0`, the forward-time domain of the initial value
problem at `t = 0`.

Source: M. J. Simpson and O. J. Maclaren, "Making predictions using poorly identified
mathematical models", Bulletin of Mathematical Biology (2024),
https://doi.org/10.1007/s11538-024-01294-0, PMCID PMC11129983, equations (3)-(5) and
Section 2.2. -/
public theorem_wanted logistic_harvesting_nonidentifiable
    (lam d K C₀ Λ κ : ℝ)
    (hlam : 0 < lam) (hd : 0 < d) (hK : 0 < K) (hne : lam ≠ d) (hC₀ : 0 < C₀)
    (hΛ : Λ = lam - d) (hκ : κ = K * Λ / lam) :
    (∀ C : ℝ, lam * C * (1 - C / K) - d * C = Λ * C * (1 - C / κ))
    ∧ (∀ t : ℝ, harvestTraj lam d K C₀ t
        = κ * C₀ / (C₀ + (κ - C₀) * Real.exp (-(Λ * t))))
    ∧ (∀ t : ℝ, 0 ≤ t → HasDerivAt (harvestTraj lam d K C₀)
        (lam * harvestTraj lam d K C₀ t * (1 - harvestTraj lam d K C₀ t / K)
          - d * harvestTraj lam d K C₀ t) t)
    ∧ (∀ C : ℝ → ℝ, C 0 = C₀ →
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt C
          (lam * C t * (1 - C t / K) - d * C t) (Set.Ici 0) t) →
        ∀ t : ℝ, 0 ≤ t → C t = harvestTraj lam d K C₀ t)
    ∧ (∀ lam' d' K' : ℝ, lam' - d' = Λ → K' * (lam' - d') / lam' = κ →
        harvestTraj lam' d' K' C₀ = harvestTraj lam d K C₀)
    ∧ (∀ μ : ℝ, max 0 Λ < μ → 0 < μ ∧ 0 < μ - Λ ∧ 0 < κ * μ / Λ ∧
        harvestTraj μ (μ - Λ) (κ * μ / Λ) C₀ = harvestTraj lam d K C₀)
    ∧ (∃ lam' d' K' : ℝ, 0 < lam' ∧ 0 < d' ∧ 0 < K' ∧
        (lam', d', K') ≠ (lam, d, K) ∧
        harvestTraj lam' d' K' C₀ = harvestTraj lam d K C₀)
    ∧ (∀ Λ' κ' t₁ t₂ t₃ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → 0 ≤ t₃ → Λ' ≠ 0 → κ' ≠ 0 →
        t₁ ≠ t₂ → t₁ ≠ t₃ → t₂ ≠ t₃ →
        logistic Λ' κ' C₀ t₁ = logistic Λ κ C₀ t₁ →
        logistic Λ' κ' C₀ t₂ = logistic Λ κ C₀ t₂ →
        logistic Λ' κ' C₀ t₃ = logistic Λ κ C₀ t₃ →
        (∃ t t' : ℝ, logistic Λ κ C₀ t ≠ logistic Λ κ C₀ t') →
        Λ' = Λ ∧ κ' = κ)
    ∧ (lam > d → Tendsto (harvestTraj lam d K C₀) atTop (𝓝 κ))
    ∧ (lam < d → Tendsto (harvestTraj lam d K C₀) atTop (𝓝 0))

end WantedExt.Biology.LogisticHarvestingNonidentifiabilityWanted
