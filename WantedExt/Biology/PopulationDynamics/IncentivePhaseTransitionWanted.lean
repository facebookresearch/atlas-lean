/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.InstitutionalIncentiveCost
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The phase transition in the optimal per-capita incentive

An institution raises every cooperator's payoff, or lowers every defector's, by a per-capita
incentive `θ`, in a well-mixed population whose strategies follow the pairwise-comparison rule.
The expected total cost of the incentive is the `expectedCost` of
`Domains.Biology.Dynamics.InstitutionalIncentiveCost`. As the intensity of selection `β` grows
past a threshold `β*`, the cost stops being monotone in `θ`: below the threshold the cheapest
admissible incentive is the smallest one, above it the cost falls again after a first rise,
and the minimum is attained at one of two places.

The sign of the derivative of the cost is read in `u = e^{β(θ+δ)}` through two explicit
functions of the source: the polynomial `P` of its equation (10) and `F = Q/(uP) - log u` of
its equation (11). The polynomial `P` has a unique positive root `u₀ > 1` and is positive
exactly beyond it, the derivative of the cost is positive where `P` is not positive, and beyond
`u₀` the derivative is a positive multiple of `F(u) - βa`, at `a = -δ`. The threshold is
`β* = F*/a` for `F*` the least value of `F` on `(u₀, ∞)`.

## Source

M. H. Duong and T. A. Han, "Cost efficiency of institutional incentives for promoting
cooperation in finite populations", *Proceedings of the Royal Society A* 477(2254) (2021),
20210568, doi:10.1098/rspa.2021.0568. Read in the preprint arXiv:2103.01131v1, whose numbering
is used here: Theorem 3.2 and Algorithm 3.3 of the main text, and the Supporting Information,
Lemma 1.3 and equations (10) and (11), Proposition 1.6, Proposition 1.8 and Example 1.1. The
published text was not checked.
-/

@[expose] public section

open Filter Finset Set
open Domains.Biology.Dynamics.InstitutionalIncentiveCost

namespace WantedExt.Biology.PopulationDynamics.IncentivePhaseTransitionWanted

/-- The harmonic number `H_N = ∑_{j=1}^{N-1} 1/j` of the source's equation (9). -/
noncomputable def harmonic (N : ℕ) : ℝ := ∑ j ∈ range (N - 1), ((j : ℝ) + 1)⁻¹

/-- The coefficients of the source's Supporting Information, for `j = 0, …, N-2`:
`a_j = H_N + 1/(N-1-j)` for reward, its equation (10), and `â_j = H_N + 1/(1+j)` for
punishment, its equation (48). -/
noncomputable def coeffA (reward : Bool) (N j : ℕ) : ℝ :=
  harmonic N + (if reward then ((N : ℝ) - 1 - (j : ℝ))⁻¹ else ((j : ℝ) + 1)⁻¹)

/-- The polynomial `Q(u) = (1+u) (∑_{j=0}^{N-2} a_j u^j) (∑_{j=0}^{N-1} u^j)` of the source's
Supporting Information, the numerator of `F`: its equation (10) for reward, its equation (49)
for punishment. -/
noncomputable def qPoly (reward : Bool) (N : ℕ) (u : ℝ) : ℝ :=
  (1 + u) * (∑ j ∈ range (N - 1), coeffA reward N j * u ^ j) * (∑ j ∈ range N, u ^ j)

/-- The polynomial `P` of the source's equation (10) for reward, its equation (48) for
punishment:

`P(u) = (1+u) [ (∑_{j=0}^{N-2} a_j u^j)(∑_{j=1}^{N-1} j u^{j-1})
              - (∑_{j=1}^{N-2} j a_j u^{j-1})(∑_{j=0}^{N-1} u^j) ]
      - (∑_{j=0}^{N-2} a_j u^j)(∑_{j=0}^{N-1} u^j)`,

with the coefficients of the case. -/
noncomputable def pPoly (reward : Bool) (N : ℕ) (u : ℝ) : ℝ :=
  (1 + u) * ((∑ j ∈ range (N - 1), coeffA reward N j * u ^ j) *
        (∑ j ∈ Icc 1 (N - 1), (j : ℝ) * u ^ (j - 1)) -
      (∑ j ∈ Icc 1 (N - 2), (j : ℝ) * coeffA reward N j * u ^ (j - 1)) *
        (∑ j ∈ range N, u ^ j)) -
    (∑ j ∈ range (N - 1), coeffA reward N j * u ^ j) * (∑ j ∈ range N, u ^ j)

/-- The function `F(u) = Q(u)/(u P(u)) - log u` of the source's equation (11) for reward, its
equation (51) for punishment. -/
noncomputable def fFun (reward : Bool) (N : ℕ) (u : ℝ) : ℝ :=
  qPoly reward N u / (u * pPoly reward N u) - Real.log u

/-- The variable `u = e^{β(θ+δ)}` in which the sign of the derivative of the cost is read. -/
noncomputable def uOf (β δ θ : ℝ) : ℝ := Real.exp (β * (θ + δ))

/-- The smallest per-capita incentive reaching a long-run cooperation frequency `ω`:
`θ₀ = log(ω/(1-ω))/((N-1)β) - δ`. -/
noncomputable def θzero (N : ℕ) (β δ ω : ℝ) : ℝ :=
  Real.log (ω / (1 - ω)) / (((N : ℝ) - 1) * β) - δ

/-- The conditions of the statements: at least three players, positive selection intensity,
negative payoff difference, and a desired frequency strictly between zero and one. -/
structure Valid (N : ℕ) (β δ ω : ℝ) : Prop where
  size : 3 ≤ N
  selection : 0 < β
  payoff : δ < 0
  level : 0 < ω ∧ ω < 1

/-- **The polynomial `P` and the function `F` govern the cost** (Lemma 1.3, equations (10) and
(11), Proposition 1.6 and Proposition 1.8 of the source's Supporting Information for reward,
and its Section 2, equations (48), (49) and (51), for punishment).

For a valid population and either case, the polynomial `P` has a unique positive root `u₀`,
`P` is positive exactly at the positive reals beyond it, and the derivative of the expected
cost is positive wherever `P(u) ≤ 0` and a positive multiple of `F(u) + βδ` wherever
`P(u) > 0`, at `u = e^{β(θ+δ)}`. The root is greater than one for reward and smaller than one
for punishment, the two being reciprocal: `P̂(u) = -u^{2N-4} P(1/u)`, Proposition 2.2 of the
Supporting Information. The cost is differentiable in `θ`, and `F` attains a least value on
`(u₀, ∞)` — Proposition 1.8 for reward and Proposition 2.4 for punishment — so the hypotheses
of the statements below can hold.

Source: Duong and Han, arXiv:2103.01131v1, Supporting Information, Lemma 1.3, equations (10)
and (11), Propositions 1.6 and 1.8, and Section 2, equations (46) to (51) with
Propositions 2.2 and 2.4. -/
theorem_wanted cost_sign_is_governed_by_F
    (reward : Bool) (N : ℕ) (β δ ω : ℝ) (hv : Valid N β δ ω) :
    ∃! u₀ : ℝ, 0 < u₀ ∧ pPoly reward N u₀ = 0 ∧
      ((if reward then 1 < u₀ else u₀ < 1) ∧
        {u : ℝ | 0 < u ∧ 0 < pPoly reward N u} = Ioi u₀ ∧
        Differentiable ℝ (expectedCost reward N β δ) ∧
        (∃ Fstar : ℝ, IsLeast (fFun reward N '' Ioi u₀) Fstar) ∧
        (∀ θ : ℝ, pPoly reward N (uOf β δ θ) ≤ 0 → 0 < deriv (expectedCost reward N β δ) θ) ∧
        ∀ θ : ℝ, 0 < pPoly reward N (uOf β δ θ) →
          ∃ k : ℝ, 0 < k ∧ deriv (expectedCost reward N β δ) θ =
            k * (fFun reward N (uOf β δ θ) + β * δ))

/-- **The phase transition in the optimal per-capita incentive** (Theorem 3.2(1) and the first
clause of Theorem 3.2(2) of the source).

Let `u₀` be the unique positive root of `P`, beyond which it is positive on the positive reals,
let `F*` be the least value of `F` on `(u₀, ∞)`, which Proposition 1.8 of the Supporting
Information attains, and let `β* = -F*/δ`. Then `β*` is positive, and for the expected cost of
institutional reward or of punishment:

1. below the threshold, `β ≤ β*`, the cost is non-decreasing on `[θ₀, ∞)`, so the cheapest
   admissible incentive is the smallest one;
2. above the threshold, `β > β*`, the derivative of the cost changes sign at least twice,
   whatever the population size: there are three incentives, in order, at which it is positive,
   negative and positive.

Source: Duong and Han, arXiv:2103.01131v1, Theorem 3.2, with Proposition 1.8 of the Supporting
Information for reward and Proposition 2.4 for punishment, which give the minimizer. -/
theorem_wanted incentive_cost_phase_transition
    (reward : Bool) (N : ℕ) (β δ ω u₀ Fstar : ℝ) (hv : Valid N β δ ω)
    (hroot : {u : ℝ | 0 < u ∧ 0 < pPoly reward N u} = Ioi u₀)
    (hFstar : IsLeast (fFun reward N '' Ioi u₀) Fstar) :
    0 < -Fstar / δ ∧
      (β ≤ -Fstar / δ →
        MonotoneOn (expectedCost reward N β δ) (Ici (θzero N β δ ω)) ∧
          IsLeast (expectedCost reward N β δ '' Ici (θzero N β δ ω))
            (expectedCost reward N β δ (θzero N β δ ω))) ∧
      (-Fstar / δ < β →
        ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧
          0 < deriv (expectedCost reward N β δ) t₁ ∧
          deriv (expectedCost reward N β δ) t₂ < 0 ∧
          0 < deriv (expectedCost reward N β δ) t₃)

/-- **The shape of the cost above the threshold, for a population of at most a hundred**
(Theorem 3.2(2) and Algorithm 3.3 of the source).

For `β > β*` and `N ≤ 100` the derivative changes sign exactly twice: there are `θ₁ < θ₂` with
the cost increasing before `θ₁`, decreasing between `θ₁` and `θ₂` and increasing after `θ₂`,
where `e^{β(θ₂+δ)}` is the largest root of `F(u) + βδ = 0` beyond `u₀`. The cheapest admissible
incentive is then `θ₀` if `θ₂ ≤ θ₀`, and otherwise one of `θ₀` and `θ₂`.

The source obtains the count of sign changes for `N ≤ 100` "by direct computations (using
Mathematica)", through the Sturm sequence of the polynomial whose positive roots it counts
(Proposition 1.8 of the Supporting Information), and conjectures that the restriction on the
population size can be removed.

Source: Duong and Han, arXiv:2103.01131v1, Theorem 3.2(2) and Algorithm 3.3, with
Proposition 1.8 of the Supporting Information for reward and Proposition 2.4 for
punishment. -/
theorem_wanted incentive_cost_two_sign_changes
    (reward : Bool) (N : ℕ) (β δ ω u₀ Fstar : ℝ) (hv : Valid N β δ ω) (hN : N ≤ 100)
    (hroot : {u : ℝ | 0 < u ∧ 0 < pPoly reward N u} = Ioi u₀)
    (hFstar : IsLeast (fFun reward N '' Ioi u₀) Fstar) (hβ : -Fstar / δ < β) :
    ∃ θ₁ θ₂ : ℝ, θ₁ < θ₂ ∧
      IsGreatest {u : ℝ | u₀ < u ∧ fFun reward N u + β * δ = 0} (uOf β δ θ₂) ∧
      StrictMonoOn (expectedCost reward N β δ) (Iic θ₁) ∧
      StrictAntiOn (expectedCost reward N β δ) (Icc θ₁ θ₂) ∧
      StrictMonoOn (expectedCost reward N β δ) (Ici θ₂) ∧
      ((θ₂ ≤ θzero N β δ ω →
          IsLeast (expectedCost reward N β δ '' Ici (θzero N β δ ω))
            (expectedCost reward N β δ (θzero N β δ ω))) ∧
        (θzero N β δ ω < θ₂ →
          IsLeast (expectedCost reward N β δ '' Ici (θzero N β δ ω))
            (min (expectedCost reward N β δ (θzero N β δ ω))
              (expectedCost reward N β δ θ₂))))

/-- **The three-player reward case** (Example 1.1 of the source's Supporting Information).

For `N = 3` the polynomial of equation (10) is `P(u) = 2u² - u - 5/2`, so it is positive at the
positive reals beyond `u₀ = (1 + √21)/4`, the function of equation (11) is

`F(u) = (u+1)(5u+4)(u²+u+1) / (u(4u² - 2u - 5)) - log u`,

and the expected cost of reward is `(9θ/4)(5 + (4e^x - 1)/(1 + e^x + e^{2x}))` at
`x = β(θ + δ)`.

The main text's Example 4.1 prints the denominator `u(2u² - u - 5/2)` without the factor one
half in its numerator, a misprint: its stated `F* ≈ 10.9291` is that of the Supporting
Information's formula.

Source: Duong and Han, arXiv:2103.01131v1, Supporting Information, Example 1.1. -/
theorem_wanted three_player_reward_case
    (β δ ω : ℝ) (hv : Valid 3 β δ ω) :
    (∀ u : ℝ, pPoly true 3 u = 2 * u ^ 2 - u - 5 / 2) ∧
      (∀ u : ℝ, 0 < u → fFun true 3 u =
        (u + 1) * (5 * u + 4) * (u ^ 2 + u + 1) / (u * (4 * u ^ 2 - 2 * u - 5))
          - Real.log u) ∧
      (∀ θ : ℝ, expectedCost true 3 β δ θ =
        9 * θ / 4 * (5 + (4 * Real.exp (β * (θ + δ)) - 1) /
          (1 + Real.exp (β * (θ + δ)) + Real.exp (2 * (β * (θ + δ))))))

end WantedExt.Biology.PopulationDynamics.IncentivePhaseTransitionWanted
