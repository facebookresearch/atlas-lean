/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.StagedWaningImmunity

/-!
# Endemic equilibria of staged waning immunity under slow waning

For the staged-waning-immunity model of
`Domains.Biology.Epidemiology.StagedWaningImmunity` (Elgart's system (2.1)), the perturbative
results for slow waning: let the parameters be admissible (`Admissible n P`), with `n ≥ 1`,
nondecreasing transmission rates `β 0 ≤ … ≤ β n` and `β 0 < β n`, and let `ω_n = boost P n`.
There is `δ₀ > 0` such that for every waning rate `δ ∈ [0, δ₀]`:

* if `(ω_n + μ) (μ + r) > β_0 ω_n + β_n μ`, the model has no feasible equilibrium with positive
  prevalence;
* if `(ω_n + μ) (μ + r) < β_0 ω_n + β_n μ`, it has exactly one, whose prevalence lies within
  `K √δ` of the root in `[0, 1]` of the prevalence equation (3.32) (`prevalenceEquation`), for a
  constant `K` independent of `δ`, and that equilibrium is locally exponentially stable, with
  forward solutions from all nearby states.

The proved part of the analysis is in the domain module: the root of the prevalence equation at
`δ = 0` (`existsUnique_prevalenceEquation`, `prevalenceEquation_ne_zero`), and the threshold
and stability analysis of the disease-free state.

## Main statements

* `endemic_equilibrium_of_slow_waning`: these two statements (Theorems 3.4 and 3.9, Lemmas 3.6
  and 3.8).

## References

* S. Elgart, *A perturbative approach to the analysis of many-compartment models characterized
  by the presence of waning immunity*, J. Math. Biol. 87 (2023) 61; preprint arXiv:2109.05605v2
  (2021), Sections 3.3 and 3.4.
-/

@[expose] public section

open Real Set Domains.Biology.Epidemiology.StagedWaningImmunity

namespace WantedExt.Biology.Epidemiology.StagedWaningImmunityWanted

/-- **Endemic equilibria of staged waning immunity under slow waning.** Let the parameters be
admissible (`Admissible n P`), with `n ≥ 1`, nondecreasing transmission rates (`β i ≤ β j` whenever
`i ≤ j ≤ n`) and `β 0 < β n`, and write `ω_n = boost P n` and `P_d = { P with δ := d }` for the
model with waning rate `d`. Then there are `δ₀ > 0` and `K` such that for every `d` with
`0 ≤ d ≤ δ₀`:

1. if `(ω_n + μ) * (μ + r) > β 0 * ω_n + β n * μ`, no feasible state `y` (`IsFeasible n y`) with
   prevalence `y (.inl ()) > 0` is an equilibrium of `field n P_d`;
2. if `(ω_n + μ) * (μ + r) < β 0 * ω_n + β n * μ`, there is exactly one feasible equilibrium `E` of
   `field n P_d` with prevalence `E (.inl ()) > 0`; it satisfies `|E (.inl ()) - x| ≤ K * √d` for
   the root `x ∈ [0, 1]` of `prevalenceEquation n P ω_n`; and it is locally exponentially stable:
   there are `η, C, α > 0` such that every state `x₀` with `‖x₀ - E‖ < η` (sup norm) is the initial
   state of a forward solution (`IsSolution n P_d`), and every forward solution `x` with `x 0 = x₀`
   satisfies `‖x t - E‖ ≤ C e^{-α t} ‖x₀ - E‖` for all `t ≥ 0`.

Under scheme A (`p n = 0`, so `ω_n = 0`) the two conditions read `μ + r > β n` and `μ + r < β n`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Theorem 3.4
(existence and uniqueness for small `δ`, for system (2.1) and so for schemes (2.3) and (2.4)),
Lemma 3.6 (location within `C √δ` of the roots of Eq. (3.32)), Lemma 3.8 (uniqueness) and Theorem
3.9 (asymptotic stability of the endemic equilibrium). -/
theorem_wanted endemic_equilibrium_of_slow_waning {n : ℕ} {P : Params} (hP : Admissible n P)
    (hn : 0 < n) (hβ : ∀ i j, i ≤ j → j ≤ n → P.β i ≤ P.β j) (hβ0 : P.β 0 < P.β n) :
    ∃ δ₀ > 0, ∃ K : ℝ, ∀ d : ℝ, 0 ≤ d → d ≤ δ₀ →
      ((P.β 0 * boost P n + P.β n * P.μ < (boost P n + P.μ) * (P.μ + P.r) →
        ∀ y, IsFeasible n y → 0 < y (.inl ()) → field n { P with δ := d } y ≠ 0) ∧
      ((boost P n + P.μ) * (P.μ + P.r) < P.β 0 * boost P n + P.β n * P.μ →
        ∃ E, IsFeasible n E ∧ 0 < E (.inl ()) ∧ field n { P with δ := d } E = 0 ∧
          (∀ y, IsFeasible n y → 0 < y (.inl ()) → field n { P with δ := d } y = 0 → y = E) ∧
          (∀ x ∈ Icc (0 : ℝ) 1, prevalenceEquation n P (boost P n) x = 0 →
            |E (.inl ()) - x| ≤ K * √d) ∧
          ∃ η C α : ℝ, 0 < η ∧ 0 < C ∧ 0 < α ∧ ∀ x₀ : Unit ⊕ Fin (n + 1) → ℝ, ‖x₀ - E‖ < η →
            (∃ x, x 0 = x₀ ∧ IsSolution n { P with δ := d } x) ∧
            ∀ x, IsSolution n { P with δ := d } x → x 0 = x₀ → ∀ t, 0 ≤ t →
              ‖x t - E‖ ≤ C * exp (-(α * t)) * ‖x₀ - E‖))

end WantedExt.Biology.Epidemiology.StagedWaningImmunityWanted
