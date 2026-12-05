/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.NoisyEvaluations
public import MathlibExt.Topology.MetricSpace.Dissimilarity

/-!
# Weakly Lipschitz mean-payoff functions

The mean-payoff function `f` of noisy evaluations `ν` on a nonempty measurable space `X`, with
best mean payoff `f*`, is weakly Lipschitz with respect to a dissimilarity `ℓ` when
`f* - f y ≤ f* - f x + max (f* - f x) (ℓ x y)` for all `x, y`: the smoothness assumption of the
hierarchical optimistic optimization of `X`-armed bandits.

## Main definitions

* `IsWeaklyLipschitz ν ℓ`: the mean-payoff function of `ν` is weakly Lipschitz with respect to
  `ℓ`.

## Main statements

* `isWeaklyLipschitz_iff`: the equivalent form `f x - f y ≤ max (f* - f x) (ℓ x y)`.
* `IsWeaklyLipschitz.of_abs_sub_le`: a mean-payoff function with `|f x - f y| ≤ ℓ x y` for all
  `x, y` is weakly Lipschitz.

## References

* S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
  Learning Research 12 (2011), 1655–1695, Section 4.1, Assumption A2.
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 3.4.2, Assumption 5.
-/

@[expose] public section

namespace Cslib.MachineLearning.OptimisticOptimization

variable {X : Type*} [MeasurableSpace X] [Nonempty X]

/-- **Weakly Lipschitz function.** Let $\ell$ be a dissimilarity on a nonempty measurable space
$\mathcal X$ and $f$ the mean-payoff function of a Markov kernel from $\mathcal X$ to $[0, 1]$,
with best mean payoff $f^* = \sup_{\mathcal X} f$. The function $f$ is *weakly Lipschitz* with
respect to $\ell$ if, for all $x, y \in \mathcal X$,

$$
f^* - f(y) \le f^* - f(x) + \max\{f^* - f(x), \ \ell(x, y)\}.
$$

Equivalently, $f(x) - f(y) \le \max\{f^* - f(x), \ell(x, y)\}$ for all $x$ and $y$
(`isWeaklyLipschitz_iff`). If $\lvert f(x) - f(y) \rvert \le \ell(x, y)$ for all $x, y$, then $f$
is weakly Lipschitz (`IsWeaklyLipschitz.of_abs_sub_le`).

Source: S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
Learning Research 12 (2011), 1655–1695, Section 4.1, Assumption A2, equations (4) and (5); and
R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
Section 3.4.2, Assumption 5. -/
def IsWeaklyLipschitz (ν : NoisyEvaluations X) (ℓ : Dissimilarity X) : Prop :=
  ∀ x y, bestMeanPayoff ν - meanPayoff ν y ≤
    bestMeanPayoff ν - meanPayoff ν x + max (bestMeanPayoff ν - meanPayoff ν x) (ℓ x y)

/- For noisy evaluations `ν` on a nonempty measurable space and a dissimilarity `ℓ`, with
mean-payoff function `f` and best mean payoff `f*`: `f` is weakly Lipschitz with respect to `ℓ`
if and only if `f x - f y ≤ max (f* - f x) (ℓ x y)` for all `x, y`. -/
theorem isWeaklyLipschitz_iff {ν : NoisyEvaluations X} {ℓ : Dissimilarity X} :
    IsWeaklyLipschitz ν ℓ ↔ ∀ x y, meanPayoff ν x - meanPayoff ν y ≤
      max (bestMeanPayoff ν - meanPayoff ν x) (ℓ x y) := by
  refine forall₂_congr fun x y ↦ ?_
  constructor <;> intro h <;> linarith

/- For noisy evaluations `ν` on a nonempty measurable space and a dissimilarity `ℓ`, with
mean-payoff function `f`: if `|f x - f y| ≤ ℓ x y` for all `x, y`, then `f` is weakly Lipschitz
with respect to `ℓ`. -/
theorem IsWeaklyLipschitz.of_abs_sub_le {ν : NoisyEvaluations X} {ℓ : Dissimilarity X}
    (h : ∀ x y, |meanPayoff ν x - meanPayoff ν y| ≤ ℓ x y) : IsWeaklyLipschitz ν ℓ :=
  isWeaklyLipschitz_iff.2 fun x y ↦ ((le_abs_self _).trans (h x y)).trans (le_max_right _ _)

end Cslib.MachineLearning.OptimisticOptimization
