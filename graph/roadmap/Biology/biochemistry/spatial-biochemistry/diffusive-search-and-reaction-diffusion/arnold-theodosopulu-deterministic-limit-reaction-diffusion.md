# Arnold-Theodosopulu theorem: the spatially discretized stochastic reaction-diffusion model converges to the deterministic reaction-diffusion equation

A stochastic model of chemical reactions in the cells of a fine lattice, with particles jumping between neighbouring cells, converges in probability to the deterministic reaction-diffusion equation as the cells shrink and particle numbers grow.

Let $[0,1]$ (or a box in $\mathbb R^d$) be divided into $N$ cells, each initially containing particle numbers of order $n$, with reactions inside each cell occurring as a density-dependent Markov chain with rates $nR(\cdot/n)$ and particles jumping to neighbouring cells at rate $DN^2$. Let $X_{N,n}(t,x)$ be the density, particles per cell divided by $n$, as a step function of $x$, and let $u$ solve $u_t=D\Delta u+R(u)$ with Neumann conditions and the limiting initial datum. Assume $R$ is Lipschitz on the relevant bounded set and $N,n\to\infty$ with the source's relation between them (for instance $N^{d}/n\to0$).

**Theorem (Arnold and Theodosopulu, 1980).** Under the hypotheses above, for every $T>0$:

$$
\sup_{0\le t\le T}\bigl\|X_{N,n}(t,\cdot)-u(t,\cdot)\bigr\|_{L^{2}}\ \xrightarrow{\ \Pr\ }\ 0 .
$$

The proof combines Kurtz-type martingale estimates for the reaction noise in each cell with semigroup bounds for the discrete Laplacian; the required growth of $n$ relative to $N$ controls the accumulated noise across cells.

## Depends on

None.

## Proof depends on

- [Kurtz's law of large numbers for density-dependent chains](../../../../Probability/markov-chains/density-dependent-markov-chains/kurtz-law-of-large-numbers-for-density-dependent.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Cell-based Markov model of reaction and diffusion.
2. Martingale decomposition of the density process and noise estimates (density-dependent law of large numbers).
3. Semigroup estimates for the discrete Laplacian and Gronwall-type stability.
4. Law of large numbers to the reaction-diffusion equation.

## Sources

- [L. Arnold and M. Theodosopulu, *Deterministic limit of the stochastic model of chemical reactions with diffusion*, Advances in Applied Probability 12(2) (1980), 367-379.](https://doi.org/10.2307/1426602)
