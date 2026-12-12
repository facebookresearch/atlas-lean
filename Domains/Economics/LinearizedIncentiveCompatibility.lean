/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.Convex.FirstOrderCondition

/-!
# A linearized sufficient condition for global incentive compatibility

An agent chooses an action `a` in a set `A ⊆ ℝ^m`, which determines the density `f(x | a)` of a
vector `x ∈ X ⊆ ℝ^n` of verifiable signals. Facing a wage schedule `w`, an agent with utility of
money `v` and cost of action `c` gets the expected utility
`EU(a) = ∫_X v(w(x)) f(x | a) dx - c(a)`. Kirkegaard's condition for an action `a*` compares the
density with its tangent plane in the action at `a*`,
`f^L(x | a, a*) = f(x | a*) + ∑_j (a_j - a*_j) f_{a_j}(x | a*)`. On a convex feasible action set,
assume that the cost is convex there and differentiable at the chosen feasible action, and that the
utility-weighted density and its utility-weighted coordinate derivatives are integrable at that
action. If the coordinate first-order equalities hold and the linearized density gives at least the
actual expected utility of money at every feasible action, then the chosen action maximizes net
expected utility on the feasible set.

## Main statements

* `globallyIncentiveCompatible_of_linearized`: the linearized sufficient condition for global
  incentive compatibility.

## Implementation notes

The partial derivatives `f_{a_j}(x | a*)` and `c_j(a*)` are `lineDeriv ℝ (f x) a* (Pi.single j 1)`
and `lineDeriv ℝ c a* (Pi.single j 1)`, the derivatives along the `j`-th coordinate, which are `0`
where the derivative does not exist; for the source's density, continuously differentiable in the
action, and its differentiable cost they are the partial derivatives of the page. Integrals are
Bochner integrals for the Lebesgue measure on `ℝ^n` restricted to `X`. The proof is Kirkegaard's:
under the first-order conditions the expected utility of money under the linearized density, minus
the tangent plane of the cost, is `EU(a*)` for every action, and a convex cost lies above its
tangent plane (`FirstOrderCondition.add_fderiv_le_of_convexOn`). It uses no property of the
utility, the wage schedule or the density, and of the cost only convexity and differentiability at
`a*`.

## References

* R. Kirkegaard, *A unifying approach to incentive compatibility in moral hazard problems*,
  Theoretical Economics 12(1) (2017) 25–51, Section 2, Section 3.1 (equations (3)–(5)) and
  Proposition 1. Read in the published version, open access under CC BY-NC 3.0.
-/

@[expose] public section

namespace Domains.Economics.LinearizedIncentiveCompatibility

open MeasureTheory

/-- **Linearized sufficient condition for global incentive compatibility.** Let `A ⊆ ℝ^m` be a
convex set of actions and `X ⊆ ℝ^n` a set of signals, let `f(x | a)` be a real function, the
signals' density under the action `a` in the source's model, `v` the agent's utility of money,
`c : ℝ^m → ℝ` his cost, convex on `A`, and `w : ℝ^n → ℝ` a wage schedule. Let `a* ∈ A` be an action
at which `c` is differentiable, and write `f_{a_j}(x | a*)` and `c_j(a*)` for the partial
derivatives of `f(x | ·)` and of `c` with respect to the `j`-th coordinate of the action at `a*`,
which are `0` where the derivative does not exist. Suppose that `∫_X v(w(x)) f(x | a*) dx`
exists, and that `w` is locally incentive compatible for `a*`: for every `j` the integral
`∫_X v(w(x)) f_{a_j}(x | a*) dx` exists and equals `c_j(a*)`. If, with
`f^L(x | a, a*) = f(x | a*) + ∑_j (a_j - a*_j) f_{a_j}(x | a*)`,
`∫_X v(w(x)) f(x | a) dx ≤ ∫_X v(w(x)) f^L(x | a, a*) dx` for every `a ∈ A`, then `w` is globally
incentive compatible for `a*`: `EU(a) ≤ EU(a*)` for every `a ∈ A`, where
`EU(a) = ∫_X v(w(x)) f(x | a) dx - c(a)`. Integrals are Lebesgue integrals over `X ⊆ ℝ^n`, read as
`0` when they do not exist.

Source's version: Kirkegaard states this for actions in a box `∏_j [a̲_j, ā_j]` with `a*` in its
interior, `n ≥ 1` signals in a box, a distribution without mass points, continuously
differentiable in the signals and the action, that differs between distinct actions on a set of
positive measure, with a strictly positive density, a utility of money that is strictly increasing,
strictly concave and `2n + 1` times differentiable, and a cost that is differentiable, strictly
increasing and convex, with `EU(a)` assumed to exist for every action. The proof needs none of
these assumptions beyond convexity of the cost on a convex set of actions, its differentiability at
`a*` and the existence of the integrals at `a*`, and the theorem is stated here without them.

Source: R. Kirkegaard, *A unifying approach to incentive compatibility in moral hazard problems*,
Theoretical Economics 12(1) (2017) 25–51, Section 2 (the model, (G-IC_{a*}) and (L-IC_{a*})),
Section 3.1 (the tangent planes `f^L` and `c^L`, equations (3)–(5)) and Proposition 1 with its
proof. -/
theorem globallyIncentiveCompatible_of_linearized {m n : ℕ} {X : Set (Fin n → ℝ)}
    {A : Set (Fin m → ℝ)} (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (v : ℝ → ℝ)
    (c : (Fin m → ℝ) → ℝ) (w : (Fin n → ℝ) → ℝ) (hc : ConvexOn ℝ A c) {astar : Fin m → ℝ}
    (hastar : astar ∈ A) (hcd : DifferentiableAt ℝ c astar)
    (hEU : IntegrableOn (fun x => v (w x) * f x astar) X)
    (hLIC : ∀ j, IntegrableOn (fun x => v (w x) * lineDeriv ℝ (f x) astar (Pi.single j 1)) X ∧
      ∫ x in X, v (w x) * lineDeriv ℝ (f x) astar (Pi.single j 1) =
        lineDeriv ℝ c astar (Pi.single j 1))
    (hlin : ∀ a ∈ A, ∫ x in X, v (w x) * f x a ≤
      ∫ x in X, v (w x) * (f x astar +
        ∑ j, (a j - astar j) * lineDeriv ℝ (f x) astar (Pi.single j 1))) :
    ∀ a ∈ A, (∫ x in X, v (w x) * f x a) - c a ≤ (∫ x in X, v (w x) * f x astar) - c astar := by
  intro a ha
  -- Under local incentive compatibility, the linearized expected utility of money is that of
  -- `a*` plus the tangent-plane increment of the cost.
  have hterm (j : Fin m) : (fun x => v (w x) * ((a j - astar j) *
      lineDeriv ℝ (f x) astar (Pi.single j 1))) =
      fun x => (a j - astar j) * (v (w x) * lineDeriv ℝ (f x) astar (Pi.single j 1)) := by
    funext x
    ring
  have hint (j : Fin m) : Integrable (fun x => v (w x) * ((a j - astar j) *
      lineDeriv ℝ (f x) astar (Pi.single j 1))) (volume.restrict X) := by
    rw [hterm j]
    exact (hLIC j).1.const_mul _
  have hsplit : ∫ x in X, v (w x) * (f x astar +
      ∑ j, (a j - astar j) * lineDeriv ℝ (f x) astar (Pi.single j 1)) =
      (∫ x in X, v (w x) * f x astar) +
        ∑ j, (a j - astar j) * lineDeriv ℝ c astar (Pi.single j 1) := by
    have hj : ∀ j ∈ Finset.univ, ∫ x in X, v (w x) * ((a j - astar j) *
        lineDeriv ℝ (f x) astar (Pi.single j 1)) =
        (a j - astar j) * lineDeriv ℝ c astar (Pi.single j 1) := fun j _ => by
      rw [hterm j, integral_const_mul, (hLIC j).2]
    simp_rw [mul_add, Finset.mul_sum]
    rw [integral_add hEU (integrable_finsetSum _ fun j _ => hint j),
      integral_finsetSum _ fun j _ => hint j, Finset.sum_congr rfl hj]
  -- The tangent plane of the convex cost lies below the cost.
  have htan : ∑ j, (a j - astar j) * lineDeriv ℝ c astar (Pi.single j 1) ≤ c a - c astar := by
    have h := MathlibExt.Analysis.Convex.FirstOrderCondition.add_fderiv_le_of_convexOn hc hastar ha
      hcd.hasFDerivAt
    have hsum : fderiv ℝ c astar (a - astar) =
        ∑ j, (a j - astar j) * lineDeriv ℝ c astar (Pi.single j 1) := by
      conv_lhs => rw [pi_eq_sum_univ' (a - astar)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, Pi.sub_apply, hcd.lineDeriv_eq_fderiv]
    rw [← hsum]
    linarith
  linarith [hlin a ha]

end Domains.Economics.LinearizedIncentiveCompatibility
