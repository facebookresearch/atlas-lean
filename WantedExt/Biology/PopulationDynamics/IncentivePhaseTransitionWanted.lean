/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Invertible
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Bounds.Basic

/-!
# The phase transition in the optimal per-capita incentive

An institution raises every cooperator's payoff, or lowers every defector's, by a per-capita
incentive `θ`, in a well-mixed population whose strategies follow the pairwise-comparison rule.
The expected total cost of the incentive is read off the fundamental matrix of the resulting
birth-and-death chain. As the intensity of selection `β` grows past a threshold `β*`, the cost
stops being monotone in `θ`: below the threshold the cheapest admissible incentive is the
smallest one, above it the cost falls again after a first rise, and the minimum is attained at
one of two places.

The functions `F` and `P` of the source, which decide the sign of the derivative of the cost,
live in its Supporting Information and are not reproduced on the page, so they are carried
here as data together with the property the source's argument uses: the derivative of the cost
and `F(u) + βδ` have the same sign, at `u = e^{β(θ+δ)}`. The page's worked case `N = 3` with
reward is stated separately, with the denominator the page corrects.

## Source

M. H. Duong and T. A. Han, "Cost efficiency of institutional incentives in finite populations",
arXiv:2103.01131, doi:10.48550/arXiv.2103.01131: Section 3, Theorem 3.2 and Algorithm 3.3, and
Section 4, Example 4.1.
-/

@[expose] public section

open Filter Finset Set

namespace WantedExt.Biology.PopulationDynamics.IncentivePhaseTransitionWanted

/-- The parameters of an institutional-incentive model: the population size, the intensity of
selection, the payoff difference, the desired cooperation level, and the smallest incentive
that reaches it. -/
structure Params where
  /-- The population size. -/
  N : ℕ
  /-- The intensity of selection. -/
  β : ℝ
  /-- The payoff difference of a cooperator over a defector, the same at every composition. -/
  δ : ℝ
  /-- The desired long-run frequency of cooperation. -/
  ω : ℝ

/-- The conditions of the phase-transition statement: at least three players, positive
selection intensity, a negative payoff difference, and a desired frequency strictly between
zero and one. -/
structure Params.Valid (p : Params) : Prop where
  size : 3 ≤ p.N
  selection : 0 < p.β
  payoff : p.δ < 0
  level : 0 < p.ω ∧ p.ω < 1

/-- The smallest per-capita incentive that reaches the desired cooperation level,
`θ₀ = log(ω / (1 - ω)) / ((N - 1) β) - δ`. -/
noncomputable def Params.θ₀ (p : Params) : ℝ :=
  Real.log (p.ω / (1 - p.ω)) / ((p.N - 1 : ℝ) * p.β) - p.δ

/-- The probability that a given cooperator-to-defector step is taken, in the
pairwise-comparison rule with the incentive `θ`; `sgn` is `1` for a step up and `-1` for a step
down. -/
noncomputable def fermi (p : Params) (θ sgn : ℝ) : ℝ :=
  (1 + Real.exp (-sgn * p.β * (p.δ + θ)))⁻¹

/-- The transient part of the birth-and-death chain on `{0, …, N}` at incentive `θ`, read on
the states `1, …, N-1`: the step up and the step down carry the pairwise-comparison
probabilities, and the rest of the mass stays. -/
noncomputable def transient (p : Params) (θ : ℝ) :
    Matrix (Fin (p.N - 1)) (Fin (p.N - 1)) ℝ :=
  fun i j =>
    let k : ℝ := (i : ℕ) + 1
    let rate : ℝ := k * ((p.N : ℝ) - k) / (p.N : ℝ) ^ 2
    if (j : ℕ) = (i : ℕ) + 1 then rate * fermi p θ 1
    else if (j : ℕ) + 1 = (i : ℕ) then rate * fermi p θ (-1)
    else if (j : ℕ) = (i : ℕ) then 1 - rate * fermi p θ 1 - rate * fermi p θ (-1)
    else 0

/-- The fundamental matrix of the transient states, `(I - U)⁻¹`. -/
noncomputable def fundamental (p : Params) (θ : ℝ) :
    Matrix (Fin (p.N - 1)) (Fin (p.N - 1)) ℝ :=
  (1 - transient p θ)⁻¹

/-- The weight of the transient state `i` when a mutant arises equally often from either
absorbing state: the mean of the first and the last row of the fundamental matrix, written as
a sum over the rows that are first or last so that no bound on the size is needed here. -/
noncomputable def visits (p : Params) (θ : ℝ) (i : Fin (p.N - 1)) : ℝ :=
  (∑ r : Fin (p.N - 1),
    if (r : ℕ) = 0 ∨ (r : ℕ) = p.N - 2 then fundamental p θ r i else 0) / 2

/-- The expected total cost of institutional reward: the incentive times the expected number of
cooperators incentivized along the way. -/
noncomputable def costReward (p : Params) (θ : ℝ) : ℝ :=
  θ * ∑ i : Fin (p.N - 1), visits p θ i * ((i : ℕ) + 1)

/-- The expected total cost of institutional punishment: the incentive times the expected
number of defectors incentivized along the way. -/
noncomputable def costPunish (p : Params) (θ : ℝ) : ℝ :=
  θ * ∑ i : Fin (p.N - 1), visits p θ i * ((p.N : ℝ) - ((i : ℕ) + 1))

/-- The variable `u = e^{β(θ + δ)}` in which the sign of the derivative of the cost is read. -/
noncomputable def uOf (p : Params) (θ : ℝ) : ℝ :=
  Real.exp (p.β * (θ + p.δ))

/-- `F` and `P` decide the sign of the derivative of the cost `E`: on the region where `P` is
positive, the derivative of `E` at `θ` and `F(u) + βδ` at `u = e^{β(θ+δ)}` have the same sign,
and `F*` is the least value of `F` on that region, attained. This is the property the source's
argument uses; its explicit `F` and `P` are in its Supporting Information. -/
structure IsSignFunction (p : Params) (E F P : ℝ → ℝ) (Fstar : ℝ) : Prop where
  positive : ∀ θ : ℝ, 0 < P (uOf p θ)
  sign_pos : ∀ θ : ℝ, 0 < deriv E θ ↔ 0 < F (uOf p θ) + p.β * p.δ
  sign_zero : ∀ θ : ℝ, deriv E θ = 0 ↔ F (uOf p θ) + p.β * p.δ = 0
  differentiable : Differentiable ℝ E
  least : IsLeast {y | ∃ u, 0 < P u ∧ F u = y} Fstar

/-- **The phase transition in the optimal per-capita incentive** (Theorem 3.2 of the source).

Let `E` be the expected total cost of reward or of punishment, let `F`, `P` be the functions
that decide the sign of its derivative, let `F*` be the least value of `F` where `P` is
positive, and let `β* = -F*/δ`, which is positive.

1. Below the threshold, `β ≤ β*`, the cost is non-decreasing in `θ`, so the cheapest admissible
   incentive is the smallest one: the minimum of `E` over `[θ₀, ∞)` is `E(θ₀)`.
2. Above the threshold, `β > β*`, the derivative changes sign at least twice, whatever the
   population size.

Source: Duong and Han, arXiv:2103.01131, Theorem 3.2(1) and the first clause of 3.2(2). -/
theorem_wanted incentive_cost_phase_transition
    (p : Params) (hp : p.Valid) (E F P : ℝ → ℝ) (Fstar : ℝ)
    (hE : IsSignFunction p E F P Fstar) :
    0 < -Fstar / p.δ ∧
      (p.β ≤ -Fstar / p.δ →
        MonotoneOn E (Ici p.θ₀) ∧ IsLeast (E '' Ici p.θ₀) (E p.θ₀)) ∧
      (-Fstar / p.δ < p.β →
        ∃ a b c : ℝ, a < b ∧ b < c ∧ 0 < deriv E a ∧ deriv E b < 0 ∧ 0 < deriv E c)

/-- **The shape of the cost above the threshold, for a population of at most a hundred**
(Theorem 3.2(2) of the source). For `β > β*` and `N ≤ 100` the derivative changes sign exactly
twice: there are `θ₁ < θ₂` with the cost increasing before `θ₁`, decreasing between `θ₁` and
`θ₂` and increasing after `θ₂`, where `θ₂ = log u₂ / β - δ` for `u₂` the largest root of
`F(u) + βδ = 0`. The cheapest admissible incentive is then `θ₀` if `θ₂ ≤ θ₀`, and otherwise one
of `θ₀` and `θ₂`.

The source proves the count of sign changes for `N ≤ 100` and conjectures it for every finite
population.

Source: Duong and Han, arXiv:2103.01131, Theorem 3.2(2) and Algorithm 3.3. -/
theorem_wanted incentive_cost_two_sign_changes
    (p : Params) (hp : p.Valid) (hN : p.N ≤ 100) (E F P : ℝ → ℝ) (Fstar : ℝ)
    (hE : IsSignFunction p E F P Fstar) (hβ : -Fstar / p.δ < p.β) :
    ∃ θ₁ θ₂ : ℝ, θ₁ < θ₂ ∧
      IsGreatest {u : ℝ | F u + p.β * p.δ = 0} (uOf p θ₂) ∧
      StrictMonoOn E (Iic θ₁) ∧ StrictAntiOn E (Icc θ₁ θ₂) ∧ StrictMonoOn E (Ici θ₂) ∧
      ((θ₂ ≤ p.θ₀ → IsLeast (E '' Ici p.θ₀) (E p.θ₀)) ∧
        (p.θ₀ < θ₂ → IsLeast (E '' Ici p.θ₀) (min (E p.θ₀) (E θ₂))))

/-- **The three-player reward case** (Example 4.1 of the source, with the page's correction).

For `N = 3` and institutional reward the cost is `E_r(θ) = (9θ/4)(5 + (4e^x - 1)/(1 + e^x +
e^{2x}))` at `x = β(θ + δ)`, and the sign of its derivative is decided by

`F(u) = (u+1)(5u+4)(u²+u+1) / (u(4u²-2u-5)) - log u`,  `P(u) = 4u² - 2u - 5`.

The source's Example 4.1 prints the denominator `u(2u² - u - 5/2)`; the form above is what its
displayed cost gives, and it is the one that reproduces its `F* ≈ 10.9291`. The two differ by
the factor two, which moves `F` but not the sign of `P`.

Source: Duong and Han, arXiv:2103.01131, Example 4.1; the correction is the page's. -/
theorem_wanted incentive_cost_three_players_reward
    (p : Params) (hp : p.Valid) (hN : p.N = 3) :
    (∀ θ : ℝ, costReward p θ =
        9 * θ / 4 * (5 + (4 * Real.exp (p.β * (θ + p.δ)) - 1) /
          (1 + Real.exp (p.β * (θ + p.δ)) + Real.exp (2 * (p.β * (θ + p.δ)))))) ∧
      IsSignFunction p (costReward p)
        (fun u => (u + 1) * (5 * u + 4) * (u ^ 2 + u + 1) / (u * (4 * u ^ 2 - 2 * u - 5))
          - Real.log u)
        (fun u => 4 * u ^ 2 - 2 * u - 5)
        (sInf {y | ∃ u, 0 < 4 * u ^ 2 - 2 * u - 5 ∧
          (u + 1) * (5 * u + 4) * (u ^ 2 + u + 1) / (u * (4 * u ^ 2 - 2 * u - 5))
            - Real.log u = y})

end WantedExt.Biology.PopulationDynamics.IncentivePhaseTransitionWanted
