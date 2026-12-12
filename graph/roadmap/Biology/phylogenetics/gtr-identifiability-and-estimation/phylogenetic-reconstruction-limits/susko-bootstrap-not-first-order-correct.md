# Susko's theorem that phylogenetic bootstrap support is not first-order correct

Phylogenetic bootstrap support is not first-order correct: when the true tree has a zero-length internal edge, the parameter lies at a nonregular boundary point of a cone-shaped constrained parameter space, and bootstrap support interpreted as a confidence level has a non-uniform limit law.

Let $\theta\in\Theta\subseteq\mathbb R^m$ collect the branch lengths of the resolutions of a node, constrained by nonnegativity, so that near a parameter $\theta_0$ with a zero internal edge the set $\Theta$ is locally a union of convex cones (one per resolution) meeting along the boundary. Let $\widehat\theta_N$ be the constrained maximum likelihood estimate from $N$ i.i.d. sites, with nonsingular Fisher information at $\theta_0$, and let bootstrap support $B_N$ for a split be the resampling probability that the bootstrap estimate lies in the cone of that split.

**Theorem (Susko, 2009).** Under the hypotheses above, $\sqrt N(\widehat\theta_N-\theta_0)$ converges to the projection of a Gaussian vector onto the tangent cone of $\Theta$ at $\theta_0$, and the limiting law of $B_N$ is not uniform on $[0,1]$, so that

$$
\lim_{N\to\infty}\mathbb P_{\theta_0}\big(1-B_N\le\alpha\big)\ne\alpha\quad\text{for some }\alpha\in(0,1).
$$

The non-uniformity is caused by the cone geometry of the constrained parameter space at a zero internal edge, not by a smooth curved boundary; Susko derives the limit law and a corresponding correction of bootstrap support.

## Depends on

- [Monte Carlo phylogenetic bootstrap support](../../inference-and-comparison/phylogenetic-bootstrap-support-definition-and-no.md)

## Proof depends on

- [Monte Carlo phylogenetic bootstrap support](../../inference-and-comparison/phylogenetic-bootstrap-support-definition-and-no.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Constrained parameter space of resolutions near a zero-length internal edge as a union of cones.
2. Chernoff-type limit of the constrained MLE as projection of a Gaussian onto the tangent cone.
3. Limit law of bootstrap support, failure of first-order correctness and the corrected support.

## Sources

- [E. Susko, *Bootstrap Support Is Not First-Order Correct*, Systematic Biology (2009)](https://doi.org/10.1093/sysbio/syp016)
