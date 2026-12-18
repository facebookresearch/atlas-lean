# Arino-Kimmel theorem on the asymptotic analysis of a cell-cycle model based on unequal division

In cell-cycle models where division time depends on a cell constituent that is shared unequally between daughters, the constituent distribution converges to a unique stable distribution with exponential growth: asynchronous exponential growth.

Let $f_n \in L^1(0, \infty)$ be the density of the content $x$ of a cell constituent in generation $n$, evolving by $f_{n+1}(y) = 2\int_0^\infty k(y, x)f_n(x)\,dx$, where $k(\cdot, x)$ is the probability density of a daughter's content given the mother's content $x$, determined by content-dependent growth and random unequal division as in the source. Assume $k$ is measurable, $\int k(y, x)\,dy = 1$, and the mixing and compactness conditions of the source, so that the operator $T f(y) = 2\int k(y, x)f(x)\,dx$ is positive, quasi-compact and irreducible on $L^1$.

**Theorem (Arino–Kimmel 1987).** Under the hypotheses above $T$ has spectral radius $2$, a simple dominant eigenvalue $2$ with a positive eigenfunction $\phi$, $\int\phi = 1$, and a spectral gap, so for every $f_0 \ge 0$ with $\int f_0 = 1$

$$
\left\lVert \frac{f_n}{2^n} - \phi \right\rVert_{L^1} \le C\,\theta^n \qquad (0 < \theta < 1) .
$$

Thus the normalized content distribution forgets the initial distribution geometrically fast, a discrete analogue of asynchronous exponential growth.

## Depends on

None.

## Proof depends on

- [Krein–Rutman theorem for $C(K)$](../../../../Analysis/operator-theory/spectral-theory/krein-rutman.md)
- [Convergence of matrix powers to the stationary distribution](../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/tendsto-pow-apply.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Unequal-division transfer operator on densities of cell content
2. Positivity, quasi-compactness and the dominant eigenvalue of the operator
3. Spectral gap and geometric convergence of the normalized distribution

## Sources

- [O. Arino and M. Kimmel, *Asymptotic Analysis of a Cell Cycle Model Based on Unequal Division*, SIAM J. Appl. Math. 47 (1987), 128-145](https://doi.org/10.1137/0147008)
