# Aubin–Lions–Simon compactness theorem

Bounded families of Bochner-measurable trajectories in a compactly embedded Banach space with uniformly controlled time derivatives are strongly precompact in space-time Lebesgue or continuous-function norms.

Let $X_0, X, X_1$ be Banach spaces with continuous embeddings $X_0 \hookrightarrow X \hookrightarrow X_1$ such that the embedding $X_0 \hookrightarrow\hookrightarrow X$ is compact, and let $T > 0$. Suppose $\mathcal{F}$ is a bounded subset of $L^p(0, T; X_0)$ whose distributional time derivatives $\{\partial_t u : u \in \mathcal{F}\}$ form a bounded subset of $L^q(0, T; X_1)$. Then:

1. if $1 \le p < \infty$ and $1 \le q \le \infty$, then $\mathcal{F}$ is relatively compact in $L^p(0, T; X)$;
2. if $p = \infty$ and $1 < q \le \infty$, then $\mathcal{F}$ is relatively compact in $C([0, T]; X)$.

The theorem is the primary compactness tool for passing to the limit in nonlinear terms of Galerkin approximations to evolution PDEs, including the incompressible Navier–Stokes equations. The proof combines Ehrling's interpolation lemma with Simon's equicontinuity criterion for time translations $\|\tau_h u - u\|_{L^p(0, T-h; X)} \to 0$ uniformly on $\mathcal{F}$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Ehrling's inequality](../../../function-spaces/ehrling-inequality.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Sources

- [J. Simon, Compact sets in the space $L^p(0, T; B)$, *Ann. Mat. Pura Appl.* 146 (1987), 65–96](https://doi.org/10.1007/BF01762360), Section 8, Corollary 4, p. 85.
- [R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001](https://doi.org/10.1090/chel/343), Chapter III, Section 2.2, Theorem 2.1, p. 271.
