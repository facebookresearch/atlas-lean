# Excess Bregman risk at a constant prediction

Let $S\subseteq\mathbb R^d$ be convex with nonempty relative interior $U$. Let $\phi:S\to\mathbb R$ be strictly convex on $S$ and differentiable on $U$ relative to the affine hull of $S$. Give the distinct points $x_1,\ldots,x_n\in S$ probabilities $p_i>0$ with $n\ge 1$ and $\sum_{i=1}^n p_i=1$. Assume their mean $\mu=\sum_{i=1}^n p_i x_i$ lies in $U$.

For the Bregman risk $J_\phi$ of this law, every prediction $s\in U$ satisfies

$$
J_\phi(s)-J_\phi(\mu)=D_\phi(\mu,s).
$$

## Depends on

- [Bregman risk of a constant prediction for a finite law](finite-bregman-risk.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [Interior of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Convex and strictly convex functions](../../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md)
- [Fréchet differentiability at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md)
- [Bregman divergence (prox-function) of a distance-generating function](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman.md)
- [Probability distributions on a finite set](../../../../../Probability/not-yet-classified/is-dist.md)
- [Expectation under a finite weight](../../../../../Probability/moments/finite-probability-moments-least-squares-and-mod/expectation.md)

## Proof depends on

None.

## Sources

- A. Banerjee, S. Merugu, I. S. Dhillon and J. Ghosh, [*Clustering with Bregman Divergences*](https://www.jmlr.org/papers/volume6/banerjee05b/banerjee05b.pdf), Journal of Machine Learning Research 6 (2005), §2, Definition 1 (p. 1708) for $D_\phi$; §3.1, Proposition 1 and the displayed calculation in its proof (p. 1710) for the hypotheses and identity.
