# Sets of majorized functions are compact and convex

In [majorization](majorizes.md), let $f : [0, 1] \to \mathbb{R}$ be non-decreasing and right-continuous, and for $\mathrm{MPS}_w(f)$ assume also $f \ge 0$, with the sets of [mean-preserving spreads](mean-preserving-spreads.md) $\mathrm{MPS}(f)$, of [weak mean-preserving spreads](weak-mean-preserving-spreads.md) $\mathrm{MPS}_w(f)$ and of [mean-preserving contractions](mean-preserving-contractions.md) $\mathrm{MPC}(f)$. Then:

1. $\mathrm{MPS}(f)$, $\mathrm{MPS}_w(f)$ and $\mathrm{MPC}(f)$ are nonempty, convex and compact in the norm topology of $L^1$, so each has an extreme point;
2. for every $g$ in one of these sets $K$ there is a Borel probability measure $\lambda_g$ on $L^1$ with $\lambda_g(\operatorname{ext} K) = 1$, the identity Bochner integrable, and $\int h\, d\lambda_g(h) = g$.

## Proof sketch

*Bounds.* If $g \in \mathrm{MPS}(f)$, then for $x < 1$ the average of $g$ over $[x, 1]$ is at most that of $f$, hence at most $f(1)$, and since $g$ is non-decreasing $g(x) \le f(1)$; subtracting the tail inequality from the equality of integrals, the average of $g$ over $[0, x]$ is at least $f(0)$, so $g(x) \ge f(0)$ almost everywhere. Likewise $0 \le g \le f(1)$ on $\mathrm{MPS}_w(f)$, and $f(0) \le g \le f(1)$ on $\mathrm{MPC}(f)$ by definition. So each set consists of non-decreasing functions with values in an interval $[c, C]$.

*Compactness.* If $c = C$ the sets have at most one element. Otherwise, given $g_n$ in one of the sets, the functions equal to $0$ on $(-\infty, 0)$, to $(g_n - c)/(C - c)$ on $[0, 1)$ and to $1$ on $[1, \infty)$ are distribution functions, so by [Helly's selection theorem](../../../Probability/convergence-of-measures/helly-s-selection-theorem/helly-selection.md) a subsequence converges at all but countably many points to a non-decreasing right-continuous limit; on $[0, 1)$ this gives $g_{n_k} \to g$ almost everywhere with $g$ non-decreasing and valued in $[c, C]$. The constant $\max(|c|, |C|)$ is integrable on $[0, 1]$, so [dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md) gives $g_{n_k} \to g$ in $L^1$, and the defining integral inequalities and equalities pass to the limit. A metric space in which every sequence has a convergent subsequence with limit in the set is compact.

*Nonemptiness and convexity.* $f \in \mathrm{MPS}(f)$ and $f \in \mathrm{MPC}(f)$, and $0 \in \mathrm{MPS}_w(f)$ because $f \ge 0$; the defining conditions are preserved by convex combinations. By [the Krein–Milman theorem](../../../Analysis/banach-spaces/duality-and-weak-topologies/krein-milman.md) each set is the closed convex hull of its extreme points, so the extreme points form a nonempty set.

*Representation.* $L^1([0, 1])$ is a separable real Banach space, hence second countable, and part 2 is [Choquet's theorem](../../../Analysis/banach-spaces/duality-and-weak-topologies/choquet-theory/choquet-representation.md) for the nonempty compact convex set $K$.

## Depends on

- [Majorization of non-decreasing functions on the unit interval](majorizes.md)
- [The mean-preserving spreads of a non-decreasing function](mean-preserving-spreads.md)
- [The weak mean-preserving spreads of a non-decreasing function](weak-mean-preserving-spreads.md)
- [The mean-preserving contractions of a non-decreasing function](mean-preserving-contractions.md)

## Proof depends on

- [Helly's selection theorem](../../../Probability/convergence-of-measures/helly-s-selection-theorem/helly-selection.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Krein–Milman theorem](../../../Analysis/banach-spaces/duality-and-weak-topologies/krein-milman.md)
- [Choquet's theorem](../../../Analysis/banach-spaces/duality-and-weak-topologies/choquet-theory/choquet-representation.md)

## Sources

- A. Kleiner, B. Moldovanu and P. Strack, "Extreme points and majorization: economic applications", *Econometrica* 89(4) (2021), 1557–1593, <https://doi.org/10.3982/ECTA18312>: Section 2, Proposition 1, with its proof in the Appendix. The page assumes $f \ge 0$ for $\mathrm{MPS}_w(f)$, as the source's Corollary 2 does, so that the set is nonempty.
