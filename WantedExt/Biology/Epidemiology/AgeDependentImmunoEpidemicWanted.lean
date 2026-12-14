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
transported coordinate; only values at ages `x ≥ 0` enter). Their general model tracks densities
`S, I, R, D` of age `x` at time `t` with distributed recovery and death kernels `r, d`; under
constant per-age recovery and death rates `γ(x), δ(x)` it reduces to the age-structured SIR
system, for `t ≥ 0`,

`∂_t S(x,t) = -α(x) S(x,t) J(t)`, `∂_t I(x,t) = α(x) S(x,t) J(t) - (γ(x)+δ(x)) I(x,t)`,

with susceptibility `α(x) > 0`, infectivity `W(y) ≥ 0` of infected individuals of age `y`, and
total infectious pressure `J(t) = ∫₀^∞ W(y) I(y,t) dy`. This file states the theorems for this
reduced system (`IsSolution`), restricted to `t ≥ 0` as an initial-value problem, matching
`MathlibExt.Analysis.ODE.IsForwardSolution`'s convention. The recovered and dead densities
`∂_t R = γ I`, `∂_t D = δ I` are decoupled from `S, I` and are not needed for the stated
results, so they are omitted.

Stating notes.

* The source's Theorem 3 claims the disease-free equilibrium `(S₀, 0, 0, 0)` is "locally
  asymptotically stable" when `ℛ₀ < 1`, but its proof establishes only that the characteristic
  equation of the linearization, `𝒢(z) = 1` (its Eq. (4.9)), has no root with `Re z ≥ 0`; and the
  disease-free equilibria are not isolated (every `(S*, 0, 0, 0)` with `S* ≥ 0` is one), so
  literal asymptotic stability does not hold. This file states the characteristic-equation form
  the proof actually gives (`reproduction_number_threshold`), following the pattern of
  `MathlibExt.Biology.Epidemiology.NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one` and
  `exists_re_pos_iff_one_lt_R0` for other next-generation-matrix threshold results.
* The final-size equation `finalSizeIntegral` keeps the page's `I₀(y)` term, generalizing the
  source's own derivation, which sets `I₀ ≡ 0` (dividing `∂_t(S+I) = -(γ+δ) I` by nothing and
  integrating from `0` to `∞` drops the initial value `I(x,0)`, giving the source's narrower
  Eqs. (4.11)-(4.13)). Keeping `I₀` and integrating the same pair of equations from `t = 0`
  gives the page's equation by the same method; see `finalSizeIntegral`'s docstring.

Not stated here: the general model with distributed recovery and death kernels and its
well-posedness (Lemma 1); the limit of the final-size root as `I₀ → 0` towards the root of the
same equation with `I₀ ≡ 0`, a continuity statement across a family of initial conditions that
needs more apparatus than a single theorem; the trivial corollary that the system stays
disease-free when `I₀ ≡ 0`; and the classical-SIR sanity check obtained by taking `S₀` constant,
constant rates, and `W` a Dirac mass at the infected individual's own age.

Source: S. Ghosh, V. Volpert, M. Banerjee, "An age-dependent immuno-epidemiological model with
distributed recovery and death rates", Journal of Mathematical Biology (2023), Eqs. (4.1)-(4.13),
Theorem 3 (Section 10, "Basic reproduction number") and the final-size relation (Section 11,
"Final size of the epidemic"), https://doi.org/10.1007/s00285-022-01855-8, PMCID PMC9838470.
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
age at time `t`, with `I` the infected density (age, then time).

Source: S. Ghosh, V. Volpert, M. Banerjee, "An age-dependent immuno-epidemiological model with
distributed recovery and death rates", Journal of Mathematical Biology (2023), Section 9
("Reduction to SIR model"), Eqs. (4.5a)-(4.5b), https://doi.org/10.1007/s00285-022-01855-8. -/
noncomputable def infectionIntegral (W : ℝ → ℝ) (I : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), W y * I y t

/-- `(S, I)` solves the reduced age-structured SIR model, as an initial-value problem on
`t ≥ 0`, with susceptibility `α`, infectivity `W`, and recovery/death rates `γ, δ`: for every
age `x` and `t ≥ 0`, `∂_t S(x,t) = -α(x) S(x,t) J(t)` and
`∂_t I(x,t) = α(x) S(x,t) J(t) - (γ(x)+δ(x)) I(x,t)`, where `J` is `infectionIntegral`. Matches
`t ≥ 0` as `MathlibExt.Analysis.ODE.IsForwardSolution` does for an initial-value problem.

Source: S. Ghosh, V. Volpert, M. Banerjee, Journal of Mathematical Biology (2023), Section 9,
Eqs. (4.5a)-(4.5b), https://doi.org/10.1007/s00285-022-01855-8. -/
structure IsSolution (α γ δ W : ℝ → ℝ) (S I : ℝ → ℝ → ℝ) : Prop where
  /-- Susceptibles are depleted at the force-of-infection rate, for `t ≥ 0`. -/
  hasDerivAt_susceptible :
    ∀ x t, 0 ≤ t → HasDerivAt (S x) (-(α x * S x t * infectionIntegral W I t)) t
  /-- Infecteds grow at the force-of-infection rate and leave at rate `γ + δ`, for `t ≥ 0`. -/
  hasDerivAt_infected :
    ∀ x t, 0 ≤ t →
      HasDerivAt (I x) (α x * S x t * infectionIntegral W I t - (γ x + δ x) * I x t) t

/-- The **reproduction number** `ℛ₀ = ∫₀^∞ W(y) α(y) S₀(y) / (γ(y)+δ(y)) dy`, with `S₀` the
disease-free susceptible density.

Source: S. Ghosh, V. Volpert, M. Banerjee, Journal of Mathematical Biology (2023), Section 10
("Basic reproduction number"), the equation preceding Theorem 3 (`ℛ₀ = 𝒢(0)`),
https://doi.org/10.1007/s00285-022-01855-8. -/
noncomputable def R0 (W α γ δ S0 : ℝ → ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), W y * α y * S0 y / (γ y + δ y)

/-- The **characteristic function** `𝒢(z) = ∫₀^∞ W(y) α(y) S₀(y) / (z + γ(y)+δ(y)) dy` of the
linearization of the model at the disease-free equilibrium: a mode `e^{zt}` of the linearized
system exists exactly when `𝒢(z) = 1`. Real-valued at real `z`, and `𝒢(0) = R0 W α γ δ S0`.

Source: S. Ghosh, V. Volpert, M. Banerjee, Journal of Mathematical Biology (2023), Section 10,
Eqs. (4.6)-(4.10), https://doi.org/10.1007/s00285-022-01855-8. -/
noncomputable def characteristicFunction (W α γ δ S0 : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), ((W y * α y * S0 y : ℝ) : ℂ) / (z + ((γ y + δ y : ℝ) : ℂ))

/-- The right-hand side of the **final-size equation**
`A = ∫₀^∞ W(y) [S₀(y)(1 - e^{-Aα(y)}) + I₀(y)] / (γ(y)+δ(y)) dy`, as a function of the
candidate cumulative force of infection `A`. The `I₀` term generalizes the source's own
equation, which sets `I₀ ≡ 0` (its derivation integrates `∂_t(S+I) = -(γ+δ) I` from `0` to `∞`
and drops the initial value `I(x,0)`, Eq. (4.12)); integrating the same pair of equations from
`t = 0` instead, keeping `I₀`, gives this equation by the same method, matching the page's
stated final-size relation.

Source: S. Ghosh, V. Volpert, M. Banerjee, Journal of Mathematical Biology (2023), Section 11
("Final size of the epidemic"), Eqs. (4.11)-(4.13) (there with `I₀ ≡ 0`),
https://doi.org/10.1007/s00285-022-01855-8. -/
noncomputable def finalSizeIntegral (W α γ δ S0 I0 : ℝ → ℝ) (A : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), W y * (S0 y * (1 - Real.exp (-(A * α y))) + I0 y) / (γ y + δ y)

/-- **Reproduction number threshold for the linearized disease-free equilibrium** (Ghosh,
Volpert and Banerjee 2023, Theorem 3, linearized form). Let `α(x) > 0` be the susceptibility,
`W(y) ≥ 0` the infectivity, `γ+δ` bounded below by some `c > 0`, `S₀(x) ≥ 0` the disease-free
susceptible density, and the integral defining `ℛ₀` finite. If `ℛ₀ < 1`, the characteristic
equation `𝒢(z) = 1` of the linearization at the disease-free equilibrium has no root with
`Re z ≥ 0` (no non-decaying linearized mode); if `ℛ₀ > 1`, it has a positive real root (a
growing linearized mode).

The source's Theorem 3 states this as Lyapunov stability, resp. instability, of the
disease-free equilibrium `(S₀, 0, 0, 0)`; its proof establishes only the characteristic-equation
form stated here (see the module docstring for why literal asymptotic stability does not hold).

Source: S. Ghosh, V. Volpert, M. Banerjee, Journal of Mathematical Biology (2023), Theorem 3 and
its proof, https://doi.org/10.1007/s00285-022-01855-8. -/
theorem_wanted reproduction_number_threshold (α γ δ W S0 : ℝ → ℝ)
    (hα : ∀ x, 0 < α x) (hW : ∀ y, 0 ≤ W y)
    (hγδ : ∃ c, 0 < c ∧ ∀ x, c ≤ γ x + δ x) (hS0 : ∀ x, 0 ≤ S0 x)
    (hint : IntegrableOn (fun y => W y * α y * S0 y / (γ y + δ y)) (Ioi 0)) :
    (R0 W α γ δ S0 < 1 →
        ∀ z : ℂ, 0 ≤ z.re → characteristicFunction W α γ δ S0 z ≠ 1) ∧
      (1 < R0 W α γ δ S0 →
        ∃ z : ℝ, 0 < z ∧ characteristicFunction W α γ δ S0 (z : ℂ) = 1)

/-- **Final size of the age-dependent immuno-epidemic SIR model** (Ghosh, Volpert and
Banerjee 2023, Section 11, final-size relation, generalized to `I₀ ≢ 0` as the page states).
Let `α(x) > 0`, `W(y) ≥ 0`, `γ+δ` bounded below by some `c > 0`, initial densities
`S₀(x), I₀(x) ≥ 0` with `∫₀^∞ W(y) I₀(y) dy > 0` (the epidemic is seeded) and the integral
defining `finalSizeIntegral` finite, and let `(S, I)` solve the model with `S(·,0) = S₀`,
`I(·,0) = I₀` and, for every age `x`, `S(x,·) → S_f(x)` as `t → ∞` (the source likewise assumes
this limit exists, rather than proving it, immediately before Eq. (4.11)). Then the final-size
equation `A = finalSizeIntegral … A` has a unique positive root, and at that root
`S_f(x) = S₀(x) e^{-Aα(x)}` for every age `x`.

Source: S. Ghosh, V. Volpert, M. Banerjee, Journal of Mathematical Biology (2023), Section 11,
Eqs. (4.11)-(4.13), https://doi.org/10.1007/s00285-022-01855-8. -/
theorem_wanted final_size (α γ δ W S0 I0 : ℝ → ℝ)
    (hα : ∀ x, 0 < α x) (hW : ∀ y, 0 ≤ W y)
    (hγδ : ∃ c, 0 < c ∧ ∀ x, c ≤ γ x + δ x)
    (hS0 : ∀ x, 0 ≤ S0 x) (hI0 : ∀ x, 0 ≤ I0 x)
    (hfin : IntegrableOn (fun y => W y * (S0 y + I0 y) / (γ y + δ y)) (Ioi 0))
    (hseed : 0 < ∫ y in Ioi (0 : ℝ), W y * I0 y)
    (S I : ℝ → ℝ → ℝ) (hsol : IsSolution α γ δ W S I)
    (hSinit : ∀ x, S x 0 = S0 x) (hIinit : ∀ x, I x 0 = I0 x)
    (Sf : ℝ → ℝ) (hSf : ∀ x, Tendsto (S x) atTop (𝓝 (Sf x))) :
    (∃! A : ℝ, 0 < A ∧ A = finalSizeIntegral W α γ δ S0 I0 A) ∧
      (∀ A : ℝ, 0 < A → A = finalSizeIntegral W α γ δ S0 I0 A →
        ∀ x, Sf x = S0 x * Real.exp (-(A * α x)))

end WantedExt.Biology.Epidemiology.AgeDependentImmunoEpidemicWanted
