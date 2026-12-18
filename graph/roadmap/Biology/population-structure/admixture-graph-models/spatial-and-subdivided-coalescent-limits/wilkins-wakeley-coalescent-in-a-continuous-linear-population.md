# Wilkins and Wakeley's coalescent in a continuous finite linear population

In a finite linear habitat with continuous dispersal, the probability of identity by descent of two genes has an explicit cosine-series expansion in their positions and approaches the panmictic value when dispersal is large.

Let a diploid population of uniform density $\rho \gt 0$ occupy the interval $[0, L]$, let offspring disperse with a Gaussian kernel of variance $\sigma^2$ per generation, reflected at the boundaries, and let mutations occur at rate $\mu \gt 0$ per gene per generation under the infinite-alleles model. Let $F(x,y)$ be the stationary probability that genes sampled at positions $x, y \in [0,L]$ are identical by descent.

**Theorem (Wilkins and Wakeley, 2002).** $F$ has the expansion

$$
F(x,y) = \sum_{k,l \ge 0} a_{kl}\,\cos\Bigl(\frac{k\pi x}{L}\Bigr)\cos\Bigl(\frac{l\pi y}{L}\Bigr),
$$

whose coefficients $a_{kl}$ solve an explicit linear system involving $\mu$, $\rho$ and the dispersal eigenvalues $\sigma^2(k^2 + l^2)\pi^2/(2L^2)$. As $\sigma^2/L^2 \to \infty$ with $\rho$, $L$, $\mu$ fixed, $F(x,y)$ converges to the panmictic value $1/(1 + 4\rho L\mu)$ uniformly in $x, y$.

## Depends on

- [Isolation by distance](../../../coalescent-theory/structured-coalescent/isolation-by-distance.md)
- [Limit $\theta/(1+\theta)$ of the equilibrium heterozygosity](../../../population-genetics/allelic-diversity-and-sampling-formulas/infinite-alleles-model-and-homozygosity/tendsto-one-sub-eq-homozygosity.md)

## Proof depends on

- [Identity by descent in the one-dimensional stepping-stone model](../../../population-genetics/wright-s-island-model/geographically-structured-populations/one-dimensional-stepping-stone-identity-by-descent.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Backward motion of two lineages as reflected diffusions on $[0,L]$ and their coalescence when close.
2. Eigenfunction (cosine) expansion of the resulting backward equation with mutation.
3. Explicit coefficients, distance dependence and the panmictic limit.

## Sources

- [Wilkins and Wakeley, *The Coalescent in a Continuous, Finite, Linear Population*, Genetics (2002)](https://doi.org/10.1093/genetics/161.2.873)
