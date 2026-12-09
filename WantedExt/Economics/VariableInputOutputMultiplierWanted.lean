/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

namespace WantedExt.Economics.VariableInputOutputMultiplierWanted

noncomputable def roundaboutF (ω ρ u : ℝ) : ℝ :=
  Real.rpow (ω + (1 - ω) * Real.rpow u ρ) (1 / ρ)

noncomputable def inputShare (ybar xbar ω ρ : ℝ) (xOpt : ℝ → ℝ) (A : ℝ) : ℝ :=
  xOpt A / (ybar * A * roundaboutF ω ρ (xOpt A / xbar))

noncomputable def ioMultiplier (Y : ℝ → ℝ) (A : ℝ) : ℝ :=
  A * deriv Y A / Y A

/-- **Variable input-output multiplier in a roundabout economy.** Fix `ω ∈ (0, 1)`
and `θ > 0` with `θ ≠ 1`, and put `ρ = (θ - 1) / θ` (hence `ρ < 1` and `ρ ≠ 0`).
Gross output is `ybar * A * F (z / xbar)` with the CES aggregator
`F u = (ω + (1 - ω) * u ^ ρ) ^ (1 / ρ)`, where `z > 0` is the good used as input
and `xbar = (1 - ω) * ybar` is the steady-state normalization. Net output is the
efficient maximum `Y A = max_{z > 0} (ybar * A * F (z / xbar) - z)`, attained at a
unique point `xOpt A`, and the input-output multiplier is `ξ = ∂ log Y / ∂ log A`.
On an open interval `J` of technologies containing `1` on which `Y` is twice
differentiable, with `s A = xOpt A / (ybar * A * F (xOpt A / xbar))` the input
share of gross output: `ξ = 1 / (1 - s)` with `ξ = 1 / ω` at `A = 1`;
`∂ log ξ / ∂ log A = (ξ - 1) * (θ - 1)`; and
`∂² log Y / ∂ (log A)² = ∂ ξ / ∂ log A = ξ * (ξ - 1) * (θ - 1)`.

Log-derivatives `∂ log f / ∂ log A` are rendered as `A * deriv f A / f A` (and
`∂ ξ / ∂ log A` as `A * deriv ξ A`); the second log-derivative of `Y` is the
second derivative of `t ↦ Real.log (Y (Real.exp t))` at `Real.log A`. Positivity
of `ybar`, of technologies in `J`, of `Y` on `J`, and the maximizer are supplied
as domain conditions for the logarithms and shares.

Source: D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic
shocks: beyond Hulten's theorem", Econometrica 87(4):1155–1203, 2019,
https://doi.org/10.3982/ECTA15202: Section 3.2, the roundabout economy, equation
(7) and Proposition 6 (variable IO multiplier). -/
theorem_wanted variableInputOutputMultiplier
    (ω θ ρ ybar xbar : ℝ)
    (hω0 : 0 < ω) (hω1 : ω < 1)
    (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (hρ : ρ = (θ - 1) / θ)
    (hybar : 0 < ybar)
    (hxbar : xbar = (1 - ω) * ybar)
    (J : Set ℝ)
    (hJopen : IsOpen J)
    (h1J : 1 ∈ J)
    (hJord : Set.OrdConnected J)
    (hJpos : ∀ A ∈ J, 0 < A)
    (xOpt Y : ℝ → ℝ)
    (hxOpt_pos : ∀ A ∈ J, 0 < xOpt A)
    (hY_eq : ∀ A ∈ J,
      Y A = ybar * A * roundaboutF ω ρ (xOpt A / xbar) - xOpt A)
    (hmax : ∀ A ∈ J, ∀ z : ℝ, 0 < z →
      ybar * A * roundaboutF ω ρ (z / xbar) - z ≤ Y A)
    (huniq : ∀ A ∈ J, ∀ z : ℝ, 0 < z →
      ybar * A * roundaboutF ω ρ (z / xbar) - z = Y A → z = xOpt A)
    (hYpos : ∀ A ∈ J, 0 < Y A)
    (hY_diff : DifferentiableOn ℝ Y J ∧ DifferentiableOn ℝ (deriv Y) J) :
    (∀ A ∈ J, ioMultiplier Y A = 1 / (1 - inputShare ybar xbar ω ρ xOpt A))
      ∧ ioMultiplier Y 1 = 1 / ω
      ∧ (∀ A ∈ J, A * deriv (ioMultiplier Y) A / ioMultiplier Y A =
          (ioMultiplier Y A - 1) * (θ - 1))
      ∧ (∀ A ∈ J, deriv (deriv (fun t => Real.log (Y (Real.exp t))))
            (Real.log A) = A * deriv (ioMultiplier Y) A
          ∧ A * deriv (ioMultiplier Y) A =
            ioMultiplier Y A * (ioMultiplier Y A - 1) * (θ - 1))

end WantedExt.Economics.VariableInputOutputMultiplierWanted
