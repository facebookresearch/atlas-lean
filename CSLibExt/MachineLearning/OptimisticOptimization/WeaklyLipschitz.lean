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

The mean-payoff function `f` of a family `(ν_x)_{x ∈ X}` of reward laws on `[0, 1]`, indexed by a
nonempty set `X`, with best mean payoff `f*`, is weakly Lipschitz with respect to a dissimilarity
`ℓ` when `f* - f y ≤ f* - f x + max (f* - f x) (ℓ x y)` for all `x, y`: the smoothness assumption of
the hierarchical optimistic optimization of `X`-armed bandits. Noisy evaluations, a Markov kernel,
are such a family through the coercion of `NoisyEvaluations`.

## Main definitions

* `IsWeaklyLipschitz ν ℓ`: the mean-payoff function of the family `ν` is weakly Lipschitz with
  respect to `ℓ`.

## Main statements

* `isWeaklyLipschitz_iff`: the equivalent form `f x - f y ≤ max (f* - f x) (ℓ x y)`.
* `IsWeaklyLipschitz.of_abs_sub_le`: a mean-payoff function with `|f x - f y| ≤ ℓ x y` for all
  `x, y` is weakly Lipschitz.

## References

* S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
  Learning Research 12 (2011), 1655–1695, Section 4.1, Assumption A2 (p. 1666) and the
  discussion of weak Lipschitzness (p. 1667).
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 3.4.2, Assumption 5.
-/

@[expose] public section

open MeasureTheory unitInterval

namespace Cslib.MachineLearning.OptimisticOptimization

variable {X : Type*} [Nonempty X]

/-- **Weakly Lipschitz function.** Let $\ell$ be a dissimilarity on a nonempty set $\mathcal X$ and
$f$ the mean-payoff function of a family $(\nu_x)_{x \in \mathcal X}$ of measures on $[0, 1]$, such
as the laws of the rewards at the points of $\mathcal X$, with best mean payoff
$f^* = \sup_{\mathcal X} f$, the supremum in $\mathbb R$, taken to be $0$ when $f$ is not bounded
above (for probability measures $f$ takes values in $[0, 1]$). The function $f$ is
*weakly Lipschitz* with respect to $\ell$ if, for all $x, y \in \mathcal X$,

$$
f^* - f(y) \le f^* - f(x) + \max\{f^* - f(x), \ \ell(x, y)\}.
$$

Equivalently, $f(x) - f(y) \le \max\{f^* - f(x), \ell(x, y)\}$ for all $x$ and $y$
(`isWeaklyLipschitz_iff`). If $\lvert f(x) - f(y) \rvert \le \ell(x, y)$ for all $x, y$, then $f$
is weakly Lipschitz (`IsWeaklyLipschitz.of_abs_sub_le`).

The source states Assumption A2 for the mean-payoff function of its reward laws, probability laws
supported in $[0, 1]$ at the arms (p. 1659): "The mean-payoff function $f$ satisfies that for all
$x, y \in \mathcal X$, $f^* - f(y) \le f^* - f(x) + \max\{f^* - f(x), \ell(x, y)\}$" (p. 1666), and
"when Assumption A2 is satisfied, we say that $f$ is weakly Lipschitz with respect to (w.r.t.)
$\ell$" (p. 1667). The definition accepts any family of measures on $[0, 1]$. The case of a Markov
kernel from a nonempty measurable space, the noisy evaluations `NoisyEvaluations X`, is this
definition through their coercion to the family $x \mapsto \nu_x$.

Source: S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
Learning Research 12 (2011), 1655–1695, Section 4.1, Assumption A2, equation (4) (p. 1666), and
equation (5) (p. 1667); and R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic
Principle Applied to Optimization and Planning*, Foundations and Trends in Machine Learning 7(1),
2014, 1–129, Section 3.4.2, Assumption 5. -/
def IsWeaklyLipschitz (ν : X → Measure I) (ℓ : Dissimilarity X) : Prop :=
  ∀ x y, bestMeanPayoff ν - meanPayoff ν y ≤
    bestMeanPayoff ν - meanPayoff ν x + max (bestMeanPayoff ν - meanPayoff ν x) (ℓ x y)

/- For a family `ν` of measures on `[0, 1]` indexed by a nonempty set and a dissimilarity `ℓ`,
with mean-payoff function `f` and best mean payoff `f*`: `f` is weakly Lipschitz with respect to
`ℓ` if and only if `f x - f y ≤ max (f* - f x) (ℓ x y)` for all `x, y`. -/
theorem isWeaklyLipschitz_iff {ν : X → Measure I} {ℓ : Dissimilarity X} :
    IsWeaklyLipschitz ν ℓ ↔ ∀ x y, meanPayoff ν x - meanPayoff ν y ≤
      max (bestMeanPayoff ν - meanPayoff ν x) (ℓ x y) := by
  refine forall₂_congr fun x y ↦ ?_
  constructor <;> intro h <;> linarith

/- For a family `ν` of measures on `[0, 1]` indexed by a nonempty set and a dissimilarity `ℓ`,
with mean-payoff function `f`: if `|f x - f y| ≤ ℓ x y` for all `x, y`, then `f` is weakly
Lipschitz with respect to `ℓ`. -/
theorem IsWeaklyLipschitz.of_abs_sub_le {ν : X → Measure I} {ℓ : Dissimilarity X}
    (h : ∀ x y, |meanPayoff ν x - meanPayoff ν y| ≤ ℓ x y) : IsWeaklyLipschitz ν ℓ :=
  isWeaklyLipschitz_iff.2 fun x y ↦ ((le_abs_self _).trans (h x y)).trans (le_max_right _ _)

end Cslib.MachineLearning.OptimisticOptimization
