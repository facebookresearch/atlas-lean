/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Extinction for a closed SEIR model with exposed-stage transmission and quarantine
-/

@[expose] public section

namespace WantedExt.Biology.SEIRQuarantineExtinctionWanted

open Filter Topology

/-- The closed SEIR vector field, with coordinates `(S, E, I, E_r, R, D, Q)`.
Source: Ben Fredj and Chérif (2020), Section 2. -/
noncomputable def field (N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 : ℝ)
    (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![-(lambda1 / N) * x 0 * x 1 - (lambda2 / N) * x 0 * x 2 - lambda3 * x 0,
    (lambda1 / N) * x 0 * x 1 + (lambda2 / N) * x 0 * x 2 - (alpha1 + alpha2) * x 1,
    alpha1 * x 1 - (beta1 + beta2) * x 2,
    alpha2 * x 1,
    beta1 * x 2,
    beta2 * x 2,
    lambda3 * x 0]

/-- **Extinction below the reproduction threshold.** For the closed SEIR model with
exposed-stage transmission and susceptible quarantine, all contact, progression, recovery and
mortality rates are positive, while the quarantine rate may be zero. Every global solution
with nonnegative initial compartments and total population `N` satisfies `E(t) → 0` and
`I(t) → 0` if `R₀ < 1`. Positivity of `N`, implicit in the normalized incidence terms, is
made explicit here; the vector field conserves the initial total.

For infected coordinates `(E, I)` at `S = N`, the new-infection and transfer matrices are
`F = [[lambda1, lambda2], [0, 0]]` and
`V = [[alpha1 + alpha2, 0], [-alpha1, beta1 + beta2]]`. The library's
next-generation reproduction number `R₀ = ρ(F V⁻¹)` is
`(lambda1 * (beta1 + beta2) + alpha1 * lambda2) / ((alpha1 + alpha2) * (beta1 + beta2))`.

Source: H. Ben Fredj and F. Chérif, "Novel Corona virus disease infection in Tunisia:
mathematical model and the impact of the quarantine strategy", arXiv:2004.10321 (2020),
Section 2 and Sections 3.2–3.3, https://doi.org/10.48550/arXiv.2004.10321. -/
theorem_wanted tendsto_zero_of_R0_lt_one (N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2 : ℝ)
    (hN : 0 < N) (hlambda1 : 0 < lambda1) (hlambda2 : 0 < lambda2) (hlambda3 : 0 ≤ lambda3)
    (halpha1 : 0 < alpha1) (halpha2 : 0 < alpha2) (hbeta1 : 0 < beta1) (hbeta2 : 0 < beta2)
    (x : ℝ → Fin 7 → ℝ)
    (hsolution : IsIntegralCurveOn x
      (fun _ => field N lambda1 lambda2 lambda3 alpha1 alpha2 beta1 beta2) (Set.Ici 0))
    (hinitial : ∀ j : Fin 7, 0 ≤ x 0 j) (hpopulation : ∑ j : Fin 7, x 0 j = N)
    (hR0 : MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
      (!![lambda1, lambda2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)
      !![alpha1 + alpha2, 0; -alpha1, beta1 + beta2] < 1) :
    Tendsto (fun t => x t 1) atTop (𝓝 0) ∧ Tendsto (fun t => x t 2) atTop (𝓝 0)

end WantedExt.Biology.SEIRQuarantineExtinctionWanted
