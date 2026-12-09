/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

@[expose] public section

open scoped Set

namespace WantedExt.Economics.FlowUtilitySingleCrossingWanted

/-- **Flow utility under the agent-optimal action is increasing and single-crossing.**
Let `Θ`, `A`, `X` be open intervals and `ũ : Θ × A × X → ℝ` (flow utility of type `θ`,
hidden action `a` and decision `x`) be twice continuously differentiable with `ũ_θ > 0`,
`ũ_aa < 0`, `ũ_θa ≥ 0`, `ũ_ax ≥ 0` and `ũ_θx ≥ 0` on its domain. Suppose that for each
`(θ, x)` the map `a ↦ ũ(θ, a, x)` attains its maximum on `A`. Then the unique maximizer
`a^*(θ, x)` is continuously differentiable, the value `v(θ, x) = max_a ũ(θ, a, x)` is twice
continuously differentiable, `v_θ > 0`, and `v_θx ≥ 0` (single crossing in type and decision).

Open intervals are formalized as open order-connected sets (`IsOpen` together with
`Set.OrdConnected`), which cover bounded and unbounded intervals alike, including
half-lines and the whole real line. Mixed partials are iterated one-variable
derivatives, e.g. `ũ_θa` is the `a`-derivative of the `θ`-derivative.

Source: P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem",
_Theoretical Economics_ 12(1) (2017), 109–139, https://doi.org/10.3982/te2127,
Section 4.1, Assumption 3, Lemma 1 (p. 123) with proof in Appendix A. In the one-period,
scalar-decision interior case, Lemma 1 gives the two derivative signs. The source does not prove
joint C² regularity of the optimized value. -/
public theorem_wanted flowUtility_optimalAction_increasing_singleCrossing
    (Theta A X : Set ℝ)
    (hTheta : IsOpen Theta ∧ Theta.OrdConnected)
    (hA : IsOpen A ∧ A.OrdConnected)
    (hX : IsOpen X ∧ X.OrdConnected)
    (u : ℝ × ℝ × ℝ → ℝ)
    (hu : ContDiffOn ℝ 2 u (Theta ×ˢ (A ×ˢ X)))
    (hpos : ∀ θ ∈ Theta, ∀ a ∈ A, ∀ x ∈ X,
      0 < deriv (fun θ' => u (θ', a, x)) θ)
    (hconc : ∀ θ ∈ Theta, ∀ a ∈ A, ∀ x ∈ X,
      deriv (fun a' => deriv (fun a'' => u (θ, a'', x)) a') a < 0)
    (htheta_a : ∀ θ ∈ Theta, ∀ a ∈ A, ∀ x ∈ X,
      0 ≤ deriv (fun a' => deriv (fun θ' => u (θ', a', x)) θ) a)
    (ha_x : ∀ θ ∈ Theta, ∀ a ∈ A, ∀ x ∈ X,
      0 ≤ deriv (fun x' => deriv (fun a' => u (θ, a', x')) a) x)
    (htheta_x : ∀ θ ∈ Theta, ∀ a ∈ A, ∀ x ∈ X,
      0 ≤ deriv (fun x' => deriv (fun θ' => u (θ', a, x')) θ) x)
    (hattain : ∀ θ ∈ Theta, ∀ x ∈ X, ∃ a ∈ A, ∀ a' ∈ A, u (θ, a', x) ≤ u (θ, a, x)) :
    ∃ (astar v : ℝ × ℝ → ℝ),
      (∀ θ ∈ Theta, ∀ x ∈ X, astar (θ, x) ∈ A ∧
        (∀ a ∈ A, u (θ, a, x) ≤ u (θ, astar (θ, x), x)) ∧
        v (θ, x) = u (θ, astar (θ, x), x)) ∧
      (∀ θ ∈ Theta, ∀ x ∈ X, ∀ a ∈ A,
        (∀ a' ∈ A, u (θ, a', x) ≤ u (θ, a, x)) → a = astar (θ, x)) ∧
      ContDiffOn ℝ 1 astar (Theta ×ˢ X) ∧
      ContDiffOn ℝ 2 v (Theta ×ˢ X) ∧
      (∀ θ ∈ Theta, ∀ x ∈ X, 0 < deriv (fun θ' => v (θ', x)) θ) ∧
      (∀ θ ∈ Theta, ∀ x ∈ X,
        0 ≤ deriv (fun x' => deriv (fun θ' => v (θ', x')) θ) x)

end WantedExt.Economics.FlowUtilitySingleCrossingWanted
