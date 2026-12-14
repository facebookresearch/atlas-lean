/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Reproduction number and final size of the age-dependent immuno-epidemic SIR model

Ghosh, Volpert and Banerjee model an epidemic in a population structured by chronological age
`x ≥ 0` (ages do not advance on the epidemic time scale: `x` is a fixed parameter, not a
transported coordinate). Their general model tracks densities `S, I, R, D` of age `x` at time
`t` with distributed recovery and death kernels `r, d`; under constant per-age recovery and
death rates `γ(x), δ(x)` and neglecting terms of order `(γ+δ)²` it reduces to the age-structured
SIR system

`∂_t S(x,t) = -α(x) S(x,t) J(t)`, `∂_t I(x,t) = α(x) S(x,t) J(t) - (γ(x)+δ(x)) I(x,t)`,

with susceptibility `α(x) > 0`, infectivity `W(y) ≥ 0` of infected individuals of age `y`, and
total infectious pressure `J(t) = ∫₀^∞ W(y) I(y,t) dy`. This file states the theorem for this
reduced system (`IsSolution`); the recovered and dead densities `∂_t R = γ I`, `∂_t D = δ I` are
decoupled from `S, I` and are not needed for the stated results, so they are omitted.

## Main definitions

* `infectionIntegral`: the total infectious pressure `J(t) = ∫₀^∞ W(y) I(y,t) dy`.
* `IsSolution`: solutions of the reduced age-structured SIR system.
* `R0`: the reproduction number `ℛ₀ = ∫₀^∞ W(y) α(y) S₀(y) / (γ(y)+δ(y)) dy`.
* `finalSizeIntegral`: the right-hand side of the final-size equation
  `A = ∫₀^∞ W(y) [S₀(y)(1 - e^{-Aα(y)}) + I₀(y)] / (γ(y)+δ(y)) dy`.
* `IsLyapunovStable`: Lyapunov stability of the disease-free equilibrium `(S₀, 0)`, uniform over
  age: closeness and stability are quantified by `∀ x, |·| < ε` rather than a function-space
  norm, generalizing the finite-dimensional pattern (`∀ i, |·| ≤ ε`) to the continuous age index.
  Instability is the negation, as `MathlibExt.Analysis.ODE.LocalExponentialStability` does for
  `IsLyapunovStable` on a normed space: "An equilibrium is unstable if it is not Lyapunov
  stable."

## Main results

* `reproduction_number_threshold`: `ℛ₀ < 1` gives Lyapunov stability of the disease-free
  equilibrium, `ℛ₀ > 1` gives instability (Theorem 1).
* `final_size`: the final-size equation `A = finalSizeIntegral … A` has a unique positive root,
  and at that root the limiting susceptible density is `S_f(x) = S₀(x) e^{-Aα(x)}` (Theorem 3,
  final size relation).

Not stated here: the general model with distributed recovery and death kernels and its
well-posedness (Lemma 1); the limit of the final-size root `A*` as the initial infected density
`I₀ → 0` towards the root of the same equation without the `I₀` term (the source's Eq. (4.12)),
a continuity statement across a family of initial conditions that needs more apparatus than a
single theorem; the trivial corollary that the system stays disease-free when `I₀ ≡ 0`; and the
classical-SIR sanity check obtained by taking `S₀` constant, constant rates, and `W` a Dirac
mass at the infected individual's own age.

Source: S. Ghosh, V. Volpert, M. Banerjee, "An age-dependent immuno-epidemiological model with
distributed recovery and death rates", Journal of Mathematical Biology (2023), Eqs. (3.2)–(3.4),
(4.1)–(4.13), Lemmas 1–4, Theorems 1 and 3, https://doi.org/10.1007/s00285-022-01855-8,
PMCID PMC9838470.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AgeDependentImmunoEpidemicWanted

open MeasureTheory Filter Set
open scoped Topology

/-- The total infectious pressure `J(t) = ∫₀^∞ W(y) I(y,t) dy` exerted on a susceptible of any
age at time `t`, with `I` the infected density (age, then time). -/
noncomputable def infectionIntegral (W : ℝ → ℝ) (I : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), W y * I y t

/-- `(S, I)` solves the reduced age-structured SIR model with susceptibility `α`, infectivity
`W`, and recovery/death rates `γ, δ`: for every age `x` and time `t`,
`∂_t S(x,t) = -α(x) S(x,t) J(t)` and `∂_t I(x,t) = α(x) S(x,t) J(t) - (γ(x)+δ(x)) I(x,t)`. -/
structure IsSolution (α γ δ W : ℝ → ℝ) (S I : ℝ → ℝ → ℝ) : Prop where
  /-- Susceptibles are depleted at the force-of-infection rate. -/
  hasDerivAt_susceptible :
    ∀ x t, HasDerivAt (S x) (-(α x * S x t * infectionIntegral W I t)) t
  /-- Infecteds grow at the force-of-infection rate and leave at rate `γ + δ`. -/
  hasDerivAt_infected :
    ∀ x t, HasDerivAt (I x) (α x * S x t * infectionIntegral W I t - (γ x + δ x) * I x t) t

/-- The **reproduction number** `ℛ₀ = ∫₀^∞ W(y) α(y) S₀(y) / (γ(y)+δ(y)) dy`, with `S₀` the
initial (disease-free) susceptible density. -/
noncomputable def R0 (W α γ δ S0 : ℝ → ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), W y * α y * S0 y / (γ y + δ y)

/-- The right-hand side of the **final-size equation**
`A = ∫₀^∞ W(y) [S₀(y)(1 - e^{-Aα(y)}) + I₀(y)] / (γ(y)+δ(y)) dy`, as a function of the
candidate cumulative force of infection `A`. -/
noncomputable def finalSizeIntegral (W α γ δ S0 I0 : ℝ → ℝ) (A : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), W y * (S0 y * (1 - Real.exp (-(A * α y))) + I0 y) / (γ y + δ y)

/-- **Lyapunov stability of the disease-free equilibrium** `(S₀, 0)`, uniform over age: for
every `ε > 0` there is `η > 0` such that every solution `(S, I)` whose initial age profile is
within `η` of the equilibrium at every age stays within `ε` of it at every age for every time
`t ≥ 0`. "Unstable" means not Lyapunov stable, as for
`MathlibExt.Analysis.ODE.LocalExponentialStability.IsLyapunovStable`. -/
def IsLyapunovStable (α γ δ W : ℝ → ℝ) (S0 : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ S I : ℝ → ℝ → ℝ, IsSolution α γ δ W S I →
    (∀ x, |S x 0 - S0 x| < η ∧ |I x 0| < η) →
    ∀ t, 0 ≤ t → ∀ x, |S x t - S0 x| < ε ∧ |I x t| < ε

/-- **Reproduction number threshold for local stability** (Ghosh, Volpert and Banerjee 2023,
Theorem 1). Let `α(x) > 0` be the susceptibility, `W(y) ≥ 0` the infectivity, `γ(x)+δ(x) > 0`
the combined recovery and death rate, and `S₀(x) ≥ 0` the disease-free susceptible density,
with `ℛ₀ = R0 W α γ δ S0` well defined (the defining integral integrable). If `ℛ₀ < 1`, the
disease-free equilibrium `(S₀, 0)` is Lyapunov stable; if `ℛ₀ > 1`, it is unstable.

Source: S. Ghosh, V. Volpert, M. Banerjee, Journal of Mathematical Biology (2023), Theorem 1,
https://doi.org/10.1007/s00285-022-01855-8. -/
theorem_wanted reproduction_number_threshold (α γ δ W S0 : ℝ → ℝ)
    (hα : ∀ x, 0 < α x) (hW : ∀ y, 0 ≤ W y) (hγδ : ∀ x, 0 < γ x + δ x)
    (hS0 : ∀ x, 0 ≤ S0 x)
    (hint : IntegrableOn (fun y => W y * α y * S0 y / (γ y + δ y)) (Ioi 0)) :
    (R0 W α γ δ S0 < 1 → IsLyapunovStable α γ δ W S0) ∧
      (1 < R0 W α γ δ S0 → ¬ IsLyapunovStable α γ δ W S0)

/-- **Final size of the age-dependent immuno-epidemic SIR model** (Ghosh, Volpert and
Banerjee 2023, Theorem 3, final size relation). Let `α(x) > 0`, `W(y) ≥ 0`, `γ(x)+δ(x) > 0`,
initial densities `S₀(x), I₀(x) ≥ 0` with `∫₀^∞ W(y) I₀(y) dy > 0` (the epidemic is seeded),
and let `(S, I)` solve the model with `S(·,0) = S₀`, `I(·,0) = I₀` and, for every age `x`,
`S(x,·) → S_f(x)` as `t → ∞`. Then the final-size equation
`A = finalSizeIntegral W α γ δ S₀ I₀ A` has a unique positive root, and at that root
`S_f(x) = S₀(x) e^{-Aα(x)}` for every age `x`.

Source: S. Ghosh, V. Volpert, M. Banerjee, Journal of Mathematical Biology (2023), Theorem 3,
https://doi.org/10.1007/s00285-022-01855-8. -/
theorem_wanted final_size (α γ δ W S0 I0 : ℝ → ℝ)
    (hα : ∀ x, 0 < α x) (hW : ∀ y, 0 ≤ W y) (hγδ : ∀ x, 0 < γ x + δ x)
    (hS0 : ∀ x, 0 ≤ S0 x) (hI0 : ∀ x, 0 ≤ I0 x)
    (hseed : 0 < ∫ y in Ioi (0 : ℝ), W y * I0 y)
    (S I : ℝ → ℝ → ℝ) (hsol : IsSolution α γ δ W S I)
    (hSinit : ∀ x, S x 0 = S0 x) (hIinit : ∀ x, I x 0 = I0 x)
    (Sf : ℝ → ℝ) (hSf : ∀ x, Tendsto (S x) atTop (𝓝 (Sf x))) :
    (∃! A : ℝ, 0 < A ∧ A = finalSizeIntegral W α γ δ S0 I0 A) ∧
      (∀ A : ℝ, 0 < A → A = finalSizeIntegral W α γ δ S0 I0 A →
        ∀ x, Sf x = S0 x * Real.exp (-(A * α x)))

end WantedExt.Biology.Epidemiology.AgeDependentImmunoEpidemicWanted
