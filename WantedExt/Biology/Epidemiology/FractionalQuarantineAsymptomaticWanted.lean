/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.FractionalQuarantineAsymptomatic

/-!
# Well-posedness and stability of the disease-free equilibrium of the fractional quarantine model

The fractional quarantine model with asymptomatic carriers, its parameters, solutions,
disease-free equilibrium `E₀` and basic reproduction number `R₀` are those of
`Domains.Biology.Epidemiology.FractionalQuarantineAsymptomatic`, which also proves that `E₀` is the
disease-free equilibrium, that `R₀` is the spectral radius of the next-generation matrix, the
dependence of `R₀` on the traced fraction, and the existence, uniqueness and formulas of the
endemic equilibrium without quarantine. The statements below record the positive invariance of
the nonnegative orthant and the existence and uniqueness of solutions on `[0, ∞)` (Theorem 1), and
the local asymptotic stability of `E₀` when `R₀ < 1` (Theorem 2) of Babaei, Ahmadi, Jafari and
Liya.

Source: A. Babaei, M. Ahmadi, H. Jafari and A. Liya, *A mathematical model to examine the effect
of quarantine on the spread of coronavirus*, Chaos, Solitons and Fractals 142 (2021) 110418,
<https://doi.org/10.1016/j.chaos.2020.110418>, Theorems 1 and 2.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.FractionalQuarantineAsymptomaticWanted

open Domains.Biology.Epidemiology.FractionalQuarantineAsymptomatic

/-- **Existence and uniqueness of solutions.** For admissible parameters and an initial state `x₀`
in the nonnegative orthant, there is a solution of the fractional quarantine model on `[0, ∞)`
(`IsSolution`) with `x 0 = x₀`, and every solution with `y 0 = x₀` agrees with it on `[0, ∞)`.

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, Section 2, Theorem 1. -/
theorem_wanted existsUnique_isSolution {p : Parameters} (hp : p.IsAdmissible) {x₀ : Fin 7 → ℝ}
    (hx₀ : ∀ i, 0 ≤ x₀ i) :
    ∃ x, IsSolution p x ∧ x 0 = x₀ ∧
      ∀ y, IsSolution p y → y 0 = x₀ → ∀ t, 0 ≤ t → y t = x t

/-- **Positive invariance of the nonnegative orthant.** For admissible parameters, every solution
of the fractional quarantine model on `[0, ∞)` (`IsSolution`) that starts in the nonnegative
orthant stays in it for all `t ≥ 0`.

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, Section 2, Theorem 1. -/
theorem_wanted isSolution_nonneg {p : Parameters} (hp : p.IsAdmissible)
    {x : ℝ → Fin 7 → ℝ} (hx : IsSolution p x) (hx₀ : ∀ i, 0 ≤ x 0 i) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin 7) : 0 ≤ x t i

/-- **Local asymptotic stability of the disease-free equilibrium.** For admissible parameters with
`R₀ < 1`, the disease-free equilibrium `E₀ = (Λ / μ^α, 0, 0, 0, 0, 0, 0)` is locally
asymptotically stable for the solutions of the fractional quarantine model
(`IsLocallyAsymptoticallyStable`).

Source: Babaei et al., Chaos, Solitons and Fractals 142 (2021) 110418, Section 2.1, Theorem 2. -/
theorem_wanted isLocallyAsymptoticallyStable_dfe {p : Parameters} (hp : p.IsAdmissible)
    (hR : p.R0 < 1) : IsLocallyAsymptoticallyStable p (dfe p)

end WantedExt.Biology.Epidemiology.FractionalQuarantineAsymptomaticWanted
