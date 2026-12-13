# Choquet-integral representation of comonotonic monetary risk measures

Let $(\Omega,\mathcal{F})$ be a measurable space and let $\rho\colon L^\infty(\Omega,\mathcal{F},P)\to\mathbb{R}$ be a monetary risk measure (monotone and cash invariant, normalized by $\rho(0)=0$) that is comonotonic: $\rho(X+Y)=\rho(X)+\rho(Y)$ whenever $X$ and $Y$ are comonotone. Define the normalized monotone set function (capacity) $c(A) = \rho(-\mathbf{1}_A)$ for $A \in \mathcal{F}$.

**Theorem (Schmeidler, 1986).** For every $X \in L^\infty(\Omega,\mathcal{F},P)$,

$$
\rho(X) = \int (-X)\,dc := \int_{-\infty}^0 \bigl(c(-X > t) - 1\bigr)\,dt + \int_0^\infty c(-X > t)\,dt,
$$

the Choquet integral of the loss $-X$ with respect to $c$. Conversely, the Choquet integral of $-X$ with respect to any monotone set function $c$ with $c(\emptyset)=0$ and $c(\Omega)=1$ defines a comonotonic monetary risk measure.

## Depends on

- [Monetary and convex risk measures](monetary-and-convex-risk-measures.md)

## Proof route

Every bounded simple random variable $-X$ can be written as a finite linear combination of indicator functions of nested upper-level sets, which are pairwise comonotone, plus a constant. Comonotonic additivity, positive homogeneity (which follows from comonotonic additivity for rational multiples and monotonicity), and cash invariance identify $\rho(X)$ with the Choquet integral on simple functions. Approximation in $L^\infty$ and Lipschitz continuity of both $\rho$ and the Choquet integral extend the identity to all $X \in L^\infty$.

## Sources

- David Schmeidler, "Integral representation without additivity", *Proceedings of the American Mathematical Society* 97(2):255–260, 1986, [doi:10.1090/s0002-9939-1986-0835875-8](https://doi.org/10.1090/s0002-9939-1986-0835875-8), Proposition (p. 256).
- Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete Time*, 4th ed., de Gruyter, 2016, [doi:10.1515/9783110463453](https://doi.org/10.1515/9783110463453), Chapter 4 (comonotonic risk measures and Choquet integrals).
