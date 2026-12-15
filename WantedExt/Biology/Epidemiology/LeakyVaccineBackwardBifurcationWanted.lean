/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation
public import Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcationBackwardBifurcationBistableParams
public import MathlibExt.Analysis.ODE.LocalExponentialStability

/-!
# Invariance, stability and backward bifurcation for the leaky-vaccine COVID-19 model

Statements for the model of
`Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation` (Tegegn and Terefe,
arXiv:2311.18369v3, Eq. (11)) that are not proved there:

* `exists_unique_solution`: for admissible parameters and a nonnegative initial state with
  `0 < N(0) ≤ Λ / μ`, there is a solution on `[0, ∞)` that stays nonnegative with
  `N(t) ≤ Λ / μ`, and every solution on `[0, ∞)` with the same initial state agrees with it
  there (Theorem 3.1).
* `globallyStable_dfe_of_perfect`: for admissible parameters with `ρ = 1`, `ω = 0` and
  `R₀ < 1`, the disease-free equilibrium is Lyapunov stable and every forward solution starting
  in `Ω` (nonnegative entries, `N(0) ≤ Λ / μ`) converges to it (Theorem 3.8).
* `not_isLyapunovStable_dfe`: for admissible parameters with `R₀ > 1`, the disease-free
  equilibrium is not Lyapunov stable (the instability in Theorem 3.4).

`backwardBifurcation_bistableParams` is proved in
`Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcationBackwardBifurcationBistableParams`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.LeakyVaccineBackwardBifurcationWanted

open Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation MathlibExt.Analysis.ODE
open Filter Topology

/-- **Positive invariance and well-posedness.** For admissible parameters and an initial state
`x₀` with nonnegative entries and `0 < N(x₀) ≤ Λ / μ`, there is a solution `x` on `[0, ∞)` with
`x 0 = x₀` whose entries stay nonnegative and whose total population stays at most `Λ / μ`, and
every solution `y` on `[0, ∞)` with `y 0 = x₀` equals `x` on `[0, ∞)`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Theorem 3.1, and Appendix A. -/
theorem_wanted exists_unique_solution {P : Params} (hP : P.Valid)
    {x₀ : Fin 4 ⊕ Fin 4 → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) (hN₀ : 0 < totalPopulation x₀)
    (hN₀' : totalPopulation x₀ ≤ P.Λ / P.μ) :
    ∃ x : ℝ → Fin 4 ⊕ Fin 4 → ℝ, x 0 = x₀ ∧
      (∀ t, 0 ≤ t → HasDerivAt x (field P (x t)) t) ∧
      (∀ t, 0 ≤ t → (∀ i, 0 ≤ x t i) ∧ totalPopulation (x t) ≤ P.Λ / P.μ) ∧
      ∀ y : ℝ → Fin 4 ⊕ Fin 4 → ℝ, y 0 = x₀ → (∀ t, 0 ≤ t → HasDerivAt y (field P (y t)) t) →
        ∀ t, 0 ≤ t → y t = x t

/-- **Global asymptotic stability of the disease-free state for a perfect vaccine.** For
admissible parameters with vaccine efficacy `ρ = 1`, no loss of immunity after recovery
(`ω = 0`) and `R₀ < 1`, the disease-free equilibrium is Lyapunov stable for the forward
solutions of the model (`IsLyapunovStable`), and every forward solution starting in the region
`Ω` of Theorem 3.1, with nonnegative entries and `N(0) ≤ Λ / μ`, converges to it as `t → ∞`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Theorem 3.8. The source does
not prove this statement: its Appendix D argues only where `A₁ = I₁ = 0`, and its estimate there
uses only `S / N ≤ 1`, which does not bring in the factor `μ / (σ + μ)` of `R₀`. -/
theorem_wanted globallyStable_dfe_of_perfect {P : Params} (hP : P.Valid) (hρ : P.ρ = 1)
    (hω : P.ω = 0) (hR : reproductionNumber P < 1) :
    IsLyapunovStable (field P) (dfe P) ∧
      ∀ x : ℝ → Fin 4 ⊕ Fin 4 → ℝ, IsForwardSolution (field P) x → (∀ i, 0 ≤ x 0 i) →
        totalPopulation (x 0) ≤ P.Λ / P.μ → Tendsto x atTop (𝓝 (dfe P))

/-- **Instability of the disease-free state above the threshold.** For admissible parameters
with `R₀ > 1`, the disease-free equilibrium is not Lyapunov stable for the forward solutions of
the model (`IsLyapunovStable`): there is `ε > 0` such that for every `r > 0` some forward
solution starts within `r` of it and later reaches distance at least `ε` from it.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Theorem 3.4 ("unstable
whenever `R₀ > 1`"). The source gives no proof: it says only that the local asymptotic stability
"follows directly from Theorem 2 of" its reference [20], P. van den Driessche and J. Watmough,
"Further notes on the basic reproduction number", in *Mathematical Epidemiology* (2008). The
threshold theorem, with instability for `R₀ > 1`, is Theorem 2 of P. van den Driessche and
J. Watmough, *Reproduction numbers and sub-threshold endemic equilibria for compartmental models
of disease transmission*, Math. Biosci. 180 (2002) 29–48. -/
theorem_wanted not_isLyapunovStable_dfe {P : Params} (hP : P.Valid)
    (hR : 1 < reproductionNumber P) : ¬ IsLyapunovStable (field P) (dfe P)

end WantedExt.Biology.Epidemiology.LeakyVaccineBackwardBifurcationWanted
