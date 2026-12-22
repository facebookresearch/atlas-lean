/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import MathlibExt.Analysis.ODE.LocalExponentialStability

/-!
# Wanted: global dynamics of a local tumour–oncolytic virus model

At the primary tumour site, normalised densities of uninfected tumour cells `x` and
virus-infected tumour cells `y` satisfy
`x' = x (1 - x - y) - θ x y / (α + y)` and `y' = r y (1 - x - y) + θ x y / (α + y) - γ y`
(`Params.field`). The statement `Params.global_dynamics` gives the absence of closed orbits in
the nonnegative quadrant and, in each parameter regime, the saddles and the globally
asymptotically stable equilibrium: the tumour-only state `(1, 0)`, a coexistence state, or the
infected-only state `(0, (r - γ) / r)`.

## References

* T. Ramaj and X. Zou, *On the treatment of melanoma: a mathematical model of oncolytic
  virotherapy*, Mathematical Biosciences 365 (2023), 109073, Section 3.1, system (12)–(13),
  Proposition 3.1 and Theorems 3.2–3.3, https://doi.org/10.1016/j.mbs.2023.109073 (preprint
  arXiv:2309.00821v1).
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.LocalOncolyticVirotherapyWanted

/-- **Parameters of the local tumour–oncolytic virus model.** The maximal infection rate `θ > 0`,
the half-saturation constant `α > 0`, the growth rate `r ∈ (0, 1)` of infected cells relative to
uninfected ones, and the virus-induced death rate `γ > 0` of infected cells.

Source: T. Ramaj and X. Zou, Mathematical Biosciences 365 (2023), 109073, Section 3.1. -/
structure Params where
  /-- The maximal infection rate `θ`. -/
  θ : ℝ
  /-- The half-saturation constant `α` of the infection. -/
  α : ℝ
  /-- The relative growth rate `r` of infected tumour cells. -/
  r : ℝ
  /-- The virus-induced death rate `γ` of infected tumour cells. -/
  γ : ℝ
  θ_pos : 0 < θ
  α_pos : 0 < α
  r_pos : 0 < r
  r_lt_one : r < 1
  γ_pos : 0 < γ

namespace Params

variable (P : Params)

/-- **The local tumour–oncolytic virus model.** The right-hand side of
`x' = x (1 - x - y) - θ x y / (α + y)`, `y' = r y (1 - x - y) + θ x y / (α + y) - γ y` at the
state `v = (x, y)` (`v 0 = x` uninfected and `v 1 = y` infected tumour cells), with Lean's
convention `a / 0 = 0` (the denominator is positive for `y ≥ 0`).

Source: T. Ramaj and X. Zou, Mathematical Biosciences 365 (2023), 109073, system (12)–(13). -/
noncomputable def field (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![v 0 * (1 - v 0 - v 1) - P.θ * v 0 * v 1 / (P.α + v 1),
    P.r * v 1 * (1 - v 0 - v 1) + P.θ * v 0 * v 1 / (P.α + v 1) - P.γ * v 1]

/-- **The nonnegative quadrant.** The states with `x, y ≥ 0`. -/
def quadrant : Set (Fin 2 → ℝ) := {v | 0 ≤ v 0 ∧ 0 ≤ v 1}

/-- **Nonnegative forward solution.** A curve that solves the model at every time `t ≥ 0` and
stays in the nonnegative quadrant. -/
def IsNonnegSolution (z : ℝ → Fin 2 → ℝ) : Prop :=
  MathlibExt.Analysis.ODE.IsForwardSolution P.field z ∧ ∀ t, 0 ≤ t → z t ∈ quadrant

/-- **Saddle.** The derivative of the model's right-hand side at `v` has a positive and a negative
real eigenvalue.

Source: T. Ramaj and X. Zou, Mathematical Biosciences 365 (2023), 109073, Section 3.1 (the
linearizations at the steady states). -/
def IsSaddle (v : Fin 2 → ℝ) : Prop :=
  ∃ μ₁ μ₂ : ℝ, μ₂ < 0 ∧ 0 < μ₁ ∧
    Module.End.HasEigenvalue (fderiv ℝ P.field v : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) μ₁ ∧
    Module.End.HasEigenvalue (fderiv ℝ P.field v : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) μ₂

/-- **Global asymptotic stability on the quadrant.** `v` is Lyapunov stable among nonnegative
forward solutions (for every `κ > 0` there is `ρ > 0` such that every nonnegative forward solution
starting within `ρ` of `v` stays within `κ` of `v`, in the sup norm), and every nonnegative forward
solution starting in the open quadrant `x, y > 0` converges to `v`.

Source: T. Ramaj and X. Zou, Mathematical Biosciences 365 (2023), 109073, Theorems 3.2 and 3.3;
the axes are invariant and carry other equilibria, so attraction is stated here from the open
quadrant. -/
def IsGloballyAsymptoticallyStable (v : Fin 2 → ℝ) : Prop :=
  (∀ κ > 0, ∃ ρ > 0, ∀ z : ℝ → Fin 2 → ℝ, P.IsNonnegSolution z → ‖z 0 - v‖ < ρ →
    ∀ t, 0 ≤ t → ‖z t - v‖ < κ) ∧
  ∀ z : ℝ → Fin 2 → ℝ, P.IsNonnegSolution z → 0 < z 0 0 → 0 < z 0 1 →
    Tendsto z atTop (𝓝 v)

/-- **The nonnegative equilibria.** The states with `x, y ≥ 0` at which the right-hand side
vanishes. -/
def nonnegEquilibria : Set (Fin 2 → ℝ) := {v | v ∈ quadrant ∧ P.field v = 0}

/-- **Global dynamics of the local tumour–oncolytic virus model.** For `θ, α, γ > 0` and
`0 < r < 1`, the model `x' = x (1 - x - y) - θ x y / (α + y)`,
`y' = r y (1 - x - y) + θ x y / (α + y) - γ y` has no closed orbits in the nonnegative quadrant
(no nonconstant periodic nonnegative forward solution), and, with stability among nonnegative
forward solutions and attraction from the open quadrant (`IsGloballyAsymptoticallyStable`):

* if `γ > max {r, θ / α}`, the only nonnegative equilibria are `(0, 0)`, a saddle, and the
  tumour-only state `(1, 0)`, which is globally asymptotically stable;
* if `r < γ < θ / α`, there is a positive coexistence equilibrium `(x*, y*)` that is globally
  asymptotically stable, and `(0, 0)` and `(1, 0)` are saddles;
* if `r > γ`: `(1, 0)` is globally asymptotically stable when `θ < α γ`; a positive
  coexistence equilibrium `(x*, y*)` exists and is globally asymptotically stable when
  `α γ < θ < γ (α / (r - γ) + 1 / r)`; and the infected-only state `(0, (r - γ) / r)` is
  globally asymptotically stable when `θ > γ (α / (r - γ) + 1 / r)`.

The source states global stability "on `ℝ²₊`"; since the axes are invariant and carry other
equilibria, attraction is stated here for solutions starting with `x, y > 0`.

Source: T. Ramaj and X. Zou, *On the treatment of melanoma: a mathematical model of oncolytic
virotherapy*, Mathematical Biosciences 365 (2023), 109073, Proposition 3.1 and Theorems 3.2 and
3.3. -/
theorem_wanted global_dynamics :
    (¬ ∃ (z : ℝ → Fin 2 → ℝ) (T : ℝ), 0 < T ∧ P.IsNonnegSolution z ∧
      (∀ t, 0 ≤ t → z (t + T) = z t) ∧ ∃ s t, 0 ≤ s ∧ 0 ≤ t ∧ z s ≠ z t) ∧
    (max P.r (P.θ / P.α) < P.γ →
      P.nonnegEquilibria = {![0, 0], ![1, 0]} ∧ P.IsSaddle ![0, 0] ∧
        P.IsGloballyAsymptoticallyStable ![1, 0]) ∧
    (P.r < P.γ → P.γ < P.θ / P.α →
      (∃ v ∈ P.nonnegEquilibria, 0 < v 0 ∧ 0 < v 1 ∧ P.IsGloballyAsymptoticallyStable v) ∧
        P.IsSaddle ![0, 0] ∧ P.IsSaddle ![1, 0]) ∧
    (P.γ < P.r →
      (P.θ < P.α * P.γ → P.IsGloballyAsymptoticallyStable ![1, 0]) ∧
      (P.α * P.γ < P.θ → P.θ < P.γ * (P.α / (P.r - P.γ) + 1 / P.r) →
        ∃ v ∈ P.nonnegEquilibria, 0 < v 0 ∧ 0 < v 1 ∧ P.IsGloballyAsymptoticallyStable v) ∧
      (P.γ * (P.α / (P.r - P.γ) + 1 / P.r) < P.θ →
        P.IsGloballyAsymptoticallyStable ![0, (P.r - P.γ) / P.r]))

end Params

end WantedExt.Biology.LocalOncolyticVirotherapyWanted
