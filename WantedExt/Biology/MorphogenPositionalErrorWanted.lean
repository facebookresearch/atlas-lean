/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MorphogenGradient
public import Mathlib.Order.Monotone.Defs

@[expose] public section

namespace WantedExt.Biology.MorphogenPositionalErrorWanted

open MathlibExt.Biology.Dynamics.MorphogenGradient

/-- The linearized positional error `√(α c(x)) / |c'(x)|` at readout position `x` of the
steady-state morphogen profile `c = profile D k j` (diffusion coefficient `D`, degradation rate `k`,
source flux `j`), for shot-noise concentration variance `α * c(x)`; `c'(x)` is the derivative of `c`
at `x`, and a zero derivative gives `0` (`t / 0 = 0`). -/
noncomputable def positionalError (D k j α x : ℝ) : ℝ :=
  Real.sqrt (α * profile D k j x) / |deriv (profile D k j) x|

/-- For all real `D`, `k`, `j`, `α` and `x`, the positional error `positionalError D k j α x`
equals `√(α c(x)) / |-c(x) / λ|`, where `c = profile D k j` and `λ = decayLength D k`. -/
theorem positionalError_eq_slope (D k j α x : ℝ) :
    positionalError D k j α x =
      Real.sqrt (α * profile D k j x) / |-profile D k j x / decayLength D k| := by
  rw [positionalError, (hasDerivAt_profile D k j x).deriv]

/-- Positional error as decay length varies with fixed diffusion coefficient and source flux;
`k = D / ℓ²` gives decay length `ℓ` and source amplitude `j₀ * ℓ / D` when `D, ℓ > 0`. -/
noncomputable def fixedFluxError (D j₀ α x ℓ : ℝ) : ℝ :=
  positionalError D (D / ℓ ^ 2) j₀ α x

/-- **Optimal morphogen decay length under fixed source flux.** Fix positive readout position
`x`, noise prefactor `α`, diffusion coefficient `D`, and source flux `j₀`. For every `ℓ > 0`,
the existing steady profile with degradation rate `D / ℓ²` has decay length `ℓ` and concentration
`c(y) = (j₀ * ℓ / D) * exp (-y / ℓ)`, so `c₀ = j₀ * ℓ / D` and `j₀ = D * c₀ / ℓ`.
With measurement standard deviation `sqrt (α * c(x))`, its linearized positional error
`sqrt (α * c(x)) / |c'(x)| = ℓ * sqrt (α * c(x)) / c(x)` equals
`sqrt (α * D / j₀) * sqrt ℓ * exp (x / (2 * ℓ))`. This error is strictly decreasing on `(0, x)`,
strictly increasing on `(x, ∞)`, and has its unique global minimum over `ℓ > 0` at `ℓ = x`.

Sources: F. Tostevin, P. R. ten Wolde and M. Howard, "Fundamental Limits to Position
Determination by Concentration Gradients", PLoS Computational Biology 3(4) (2007), e78,
Results and Methods, https://doi.org/10.1371/journal.pcbi.0030078;
T. Gregor, D. W. Tank, E. F. Wieschaus and W. Bialek, "Probing the Limits to Positional
Information", Cell 130(1) (2007), 153–164, https://doi.org/10.1016/j.cell.2007.05.025. -/
public theorem_wanted optimal_decayLength (x α D j₀ : ℝ)
    (hx : 0 < x) (hα : 0 < α) (hD : 0 < D) (hj₀ : 0 < j₀) :
    (∀ ℓ : ℝ, 0 < ℓ →
      decayLength D (D / ℓ ^ 2) = ℓ ∧
      (∀ y : ℝ, profile D (D / ℓ ^ 2) j₀ y =
        (j₀ * ℓ / D) * Real.exp (-y / ℓ)) ∧
      fixedFluxError D j₀ α x ℓ =
        ℓ * Real.sqrt (α * profile D (D / ℓ ^ 2) j₀ x) / profile D (D / ℓ ^ 2) j₀ x ∧
      fixedFluxError D j₀ α x ℓ =
        Real.sqrt (α * D / j₀) * Real.sqrt ℓ * Real.exp (x / (2 * ℓ))) ∧
    StrictAntiOn (fixedFluxError D j₀ α x) (Set.Ioo 0 x) ∧
    StrictMonoOn (fixedFluxError D j₀ α x) (Set.Ioi x) ∧
    (∀ ℓ : ℝ, 0 < ℓ →
      fixedFluxError D j₀ α x x ≤ fixedFluxError D j₀ α x ℓ ∧
      (fixedFluxError D j₀ α x ℓ = fixedFluxError D j₀ α x x ↔ ℓ = x))

end WantedExt.Biology.MorphogenPositionalErrorWanted
