/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.DelayedHIVEducation
public import Domains.Biology.Epidemiology.DelayedHIVEducationNonnegOfInPhaseSet
public import Domains.Biology.Epidemiology.DelayedHIVEducationPermanence

/-!
# Positivity, permanence and endemic stability of the delayed HIV/AIDS model

The delayed HIV/AIDS model with education campaigns of Denu, Ngoma and Salako (2021), its
equilibria, the endemic equilibrium function `G`, the characteristic function and linear
stability, the phase set `𝒳_u`, the threshold results for the disease-free equilibrium and the
eventual upper bound on the infected class are in
`Domains.Biology.Epidemiology.DelayedHIVEducation`. `nonneg_of_inPhaseSet` is proved in
`Domains.Biology.Epidemiology.DelayedHIVEducationNonnegOfInPhaseSet`. The statements in this
module are the results of arXiv:2101.05925v2 whose proofs use persistence theory for semiflows or
a bifurcation analysis. Both assume admissible parameters (`Params.Admissible`):

* `permanence`: if `β₁, β₂ ≤ β₀` and `β₀ > 𝒟₀`, then for the solutions whose initial state with
  history `I` lies in `𝒳_u`, with `S₀(0) > 0` and `I > 0` on `[-u, 0]`, the infected class is
  uniformly permanent, with one lower bound for all of them, and
  `limsup I ≥ μ (β₀ - 𝒟₀) / (𝒟₀ (β₀ + (q / η) γ))` (Theorem 1.6 and Lemma 5.1).
* `endemic_isLinearlyStable_of_u_eq_zero`: without delay and under
  `𝒟₀ (𝒟₀ + (q / η) γ) ≥ (q / η) (β₁ γ₁ + β₂ γ₂)`, the endemic equilibrium is linearly stable
  for `β₀` in an interval `(𝒟₀, β₀,max)` and not linearly stable at a finite endpoint
  (Theorem 1.5).

## References

* D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
  education campaigns", arXiv:2101.05925v2 (2021); published in Computational and Applied
  Mathematics 40(6) (2021), article 210, doi:10.1007/s40314-021-01601-8. Statement numbers here
  are those of the arXiv version.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.DelayedHIVEducationWanted

open Filter Set Domains.Biology.Epidemiology.DelayedHIVEducation

/-- **Linear stability of the endemic equilibrium without delay.** Let the parameters `p` be
admissible (`Params.Admissible`) with no delay, `u = 0`, and suppose
`(q / η) (β₁ γ₁ + β₂ γ₂) ≤ 𝒟₀ (𝒟₀ + (q / η) γ)` with `𝒟₀` the critical death rate
(`Params.D₀`) and `γ = γ₀ + γ₁ + γ₂` (`Params.γ`). Write `p_b` for the parameters `p` with `β₀`
replaced by `b`. Then there is `β₀,max ∈ (𝒟₀, ∞]` such that:

1. for every `b` with `𝒟₀ < b < β₀,max`, every endemic equilibrium of `p_b` (an equilibrium
   `(s₀, s₁, s₂, z, i)` with `i > 0`, `Params.IsEquilibrium`) is linearly stable
   (`Params.IsLinearlyStable`); for such `b` there is exactly one
   (`Params.existsUnique_endemicEquilibrium`);
2. if `β₀,max = b` is finite, then `p_b` has an endemic equilibrium that is not linearly stable.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, Theorem 1.5 with condition (1.18),
proved in Section 4. -/
theorem_wanted endemic_isLinearlyStable_of_u_eq_zero (p : Params) (hp : p.Admissible)
    (hu : p.u = 0)
    (hcond : p.q / p.η * (p.β₁ * p.γ₁ + p.β₂ * p.γ₂) ≤ p.D₀ * (p.D₀ + p.q / p.η * p.γ)) :
    ∃ βmax : WithTop ℝ, (p.D₀ : WithTop ℝ) < βmax ∧
      (∀ b : ℝ, p.D₀ < b → (b : WithTop ℝ) < βmax →
        ∀ s₀ s₁ s₂ z i, ({ p with β₀ := b } : Params).IsEquilibrium s₀ s₁ s₂ z i → 0 < i →
          ({ p with β₀ := b } : Params).IsLinearlyStable s₀ s₁ s₂ z i) ∧
      (∀ b : ℝ, (b : WithTop ℝ) = βmax →
        ∃ s₀ s₁ s₂ z i, ({ p with β₀ := b } : Params).IsEquilibrium s₀ s₁ s₂ z i ∧ 0 < i ∧
          ¬ ({ p with β₀ := b } : Params).IsLinearlyStable s₀ s₁ s₂ z i)

end WantedExt.Biology.Epidemiology.DelayedHIVEducationWanted
