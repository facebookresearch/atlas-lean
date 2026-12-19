# The mean uniquely minimises Bregman risk for a finite law

Let $S\subseteq\mathbb R^d$ be convex with nonempty relative interior $U$. Let $\phi:S\to\mathbb R$ be strictly convex on $S$ and differentiable on $U$ relative to the affine hull of $S$. Give the distinct points $x_1,\ldots,x_n\in S$ probabilities $p_i>0$ with $n\ge 1$ and $\sum_{i=1}^n p_i=1$. Assume their mean $\mu=\sum_{i=1}^n p_i x_i$ lies in $U$.

Among all constant predictions $s\in U$, the unique minimiser of the Bregman risk $J_\phi(s)$ is $\mu$. In other words, $J_\phi(\mu)<J_\phi(s)$ whenever $s\in U$ and $s\ne\mu$.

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

- [Excess Bregman risk at a constant prediction](finite-bregman-excess-risk.md)
- [Elementary properties of generalized Bregman distances](../../../../../Analysis/function-spaces/variational-and-total-variation-regularization/bregman-distance-basic-properties.md), part 1, for nonnegativity and the equality case.

## Related topics

- [Bregman Mean Minimizer](../../../../../Probability/not-yet-classified/part-17/integral-bregman-mean-le.md)

## Sources

- A. Banerjee, S. Merugu, I. S. Dhillon and J. Ghosh, [*Clustering with Bregman Divergences*](https://www.jmlr.org/papers/volume6/banerjee05b/banerjee05b.pdf), Journal of Machine Learning Research 6 (2005), §2, Definition 1 (p. 1708) for the divergence; §3.1, Proposition 1 and proof (pp. 1710–1711) for uniqueness and the minimiser; Appendix A, Property 1 (p. 1740) for the equality criterion.
