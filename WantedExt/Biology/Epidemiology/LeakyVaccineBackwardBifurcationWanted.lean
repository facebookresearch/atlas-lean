/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation

/-!
# Invariance and backward bifurcation for the leaky-vaccine COVID-19 model

Statements for the model of
`Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation` (Tegegn and Terefe,
arXiv:2311.18369v3, Eq. (11)) that are not proved there:

* `exists_unique_solution`: for admissible parameters and a nonnegative initial state with
  `0 < N(0) ≤ Λ / μ`, there is a solution on `[0, ∞)` that stays nonnegative with
  `N(t) ≤ Λ / μ`, and every solution on `[0, ∞)` with the same initial state agrees with it
  there (Theorem 3.1).
* `backwardBifurcation_bistableParams`: varying `β` in `bistableParams` (`ρ = 3/4`), for every
  `ε > 0` there is a transmission rate with `1 - ε < R₀ < 1` for which an equilibrium with all
  entries positive lies within `ε` of the disease-free state (Theorem 3.7, for that family).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.LeakyVaccineBackwardBifurcationWanted

open Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation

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

/-- **Backward bifurcation in the `bistableParams` family.** For every `ε > 0` there are a
transmission rate `β` with `1 - ε < R₀ < 1` for `bistableParams` with that `β`, and an
equilibrium of that model whose entries are all positive and whose sup-norm distance to the
disease-free state is less than `ε`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Theorem 3.7, and Appendix C. -/
theorem_wanted backwardBifurcation_bistableParams {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ, 1 - ε < reproductionNumber { bistableParams with β := β } ∧
      reproductionNumber { bistableParams with β := β } < 1 ∧
      ∃ x : Fin 4 ⊕ Fin 4 → ℝ, (∀ i, 0 < x i) ∧ field { bistableParams with β := β } x = 0 ∧
        ‖x - dfe bistableParams‖ < ε

end WantedExt.Biology.Epidemiology.LeakyVaccineBackwardBifurcationWanted
