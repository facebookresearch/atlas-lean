/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace WantedExt.Biology.TumourFreeThresholdWanted

open Filter
open scoped Topology

/-- Coordinates `(T, C, D, I₂, I₁₂, Z)`, with the maximum norm. -/
abbrev State := Fin 6 → ℝ

/-- The dendritic-cell–cytokine–anti-PD-L1 vector field, in the coordinate order of `State`.
The parameter `lam` is the IL-2 production rate λ. -/
noncomputable def vectorField (α β γ φ ρ κ μ ω lam d ψ a : ℝ) (x : State) : State :=
  ![α * x 0 * (1 - β * x 0) - γ * x 0 - φ * x 1 * x 0,
    φ * x 1 * x 0 + ρ * x 1 * x 2 - κ * x 1,
    μ - ρ * x 1 * x 2 - (ω + lam) * x 2,
    lam * x 2 - d * x 3,
    d * x 3 - ψ * x 4,
    ψ * x 4 - a * x 5]

/-- Lyapunov stability on the full real state space: every forward solution on a finite
interval starting sufficiently close to `e` stays close through its endpoint. -/
def IsLyapunovStable (F : State → State) (e : State) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (x : ℝ → State) (t : ℝ), 0 ≤ t →
    IsIntegralCurveOn x (fun _ => F) (Set.Icc 0 t) → ‖x 0 - e‖ < δ → ‖x t - e‖ < ε

/-- Local asymptotic stability on the full real state space: Lyapunov stability, together
with a neighbourhood in which every initial state has a forward solution on `[0, ∞)` and
all such solutions converge to `e`. Derivatives at interval endpoints are within the interval. -/
def IsLocallyAsymptoticallyStable (F : State → State) (e : State) : Prop :=
  IsLyapunovStable F e ∧
    ∃ δ > 0, ∀ y : State, ‖y - e‖ < δ →
      (∃ x : ℝ → State, x 0 = y ∧
        IsIntegralCurveOn x (fun _ => F) (Set.Ici 0)) ∧
      ∀ x : ℝ → State, x 0 = y →
        IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) → Tendsto x atTop (𝓝 e)

/-- **Tumour-free threshold.** With all twelve parameters positive, the tumour-free,
T-cell-free state `E₀` is an equilibrium. Its Jacobian in `(T, C, D, I₂, I₁₂, Z)` order is
lower triangular with eigenvalues `α - γ`, `μ * ρ / (λ + ω) - κ = κ * (R₀ - 1)`,
`-(λ + ω)`, `-d`, `-ψ`, and `-a`. The characteristic polynomial records algebraic
multiplicities, and the complex spectrum contains exactly these values. The equilibrium is
locally asymptotically stable if `α < γ` and `R₀ < 1`, and Lyapunov unstable if
`α > γ` or `R₀ > 1`. Stability refers to the ordinary differential equations given by
`vectorField` on the full real state space; the equality thresholds are left unspecified.

Source: K. S. Nisar, M. O. Kulachi, A. Ahmad, M. Farman, M. Saqib, and M. U. Saleem,
"Fractional order cancer model infection in human with CD8+ T cells and anti-PD-L1 therapy:
simulations and control strategy", Scientific Reports 14 (2024), model (1), equilibrium `D₁`,
reproduction number `R₀`, and Theorem 1. https://doi.org/10.1038/s41598-024-66593-x -/
theorem_wanted tumourFree_linearization_and_stability
    (α β γ φ ρ κ μ ω lam d ψ a : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hφ : 0 < φ)
    (hρ : 0 < ρ) (hκ : 0 < κ) (hμ : 0 < μ) (hω : 0 < ω)
    (hlam : 0 < lam) (hd : 0 < d) (hψ : 0 < ψ) (ha : 0 < a) :
    let F := vectorField α β γ φ ρ κ μ ω lam d ψ a
    let E₀ : State := ![0, 0, μ / (ω + lam), lam * μ / (d * (ω + lam)),
      lam * μ / (ψ * (ω + lam)), lam * μ / (a * (ω + lam))]
    let R₀ := μ * ρ / (κ * (lam + ω))
    let J : Matrix (Fin 6) (Fin 6) ℝ :=
      !![α - γ, 0, 0, 0, 0, 0;
         0, μ * ρ / (lam + ω) - κ, 0, 0, 0, 0;
         0, -(ρ * μ / (ω + lam)), -(lam + ω), 0, 0, 0;
         0, 0, lam, -d, 0, 0;
         0, 0, 0, d, -ψ, 0;
         0, 0, 0, 0, ψ, -a]
    let eigenvalues : Fin 6 → ℝ :=
      ![α - γ, μ * ρ / (lam + ω) - κ, -(lam + ω), -d, -ψ, -a]
    F E₀ = 0 ∧
      HasFDerivAt F (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) E₀ ∧
      J.IsLowerTriangular ∧
      J.charpoly = ∏ i, (Polynomial.X - Polynomial.C (eigenvalues i)) ∧
      (∀ z : ℂ, z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
        ∃ i : Fin 6, z = (eigenvalues i : ℂ)) ∧
      μ * ρ / (lam + ω) - κ = κ * (R₀ - 1) ∧
      (α < γ ∧ R₀ < 1 → IsLocallyAsymptoticallyStable F E₀) ∧
      (α > γ ∨ R₀ > 1 → ¬ IsLyapunovStable F E₀)

end WantedExt.Biology.TumourFreeThresholdWanted
