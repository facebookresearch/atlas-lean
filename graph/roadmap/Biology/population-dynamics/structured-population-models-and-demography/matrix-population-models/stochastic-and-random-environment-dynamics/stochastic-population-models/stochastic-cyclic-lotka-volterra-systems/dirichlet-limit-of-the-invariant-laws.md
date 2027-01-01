# Dirichlet limit of the invariant laws

This page concerns the stationary behaviour of the stochastic cyclic Lotka–Volterra (rock–paper–scissors) particle system with $N$ individuals and spontaneous switching rate $a > 0$. It asks what the invariant law of the state fractions looks like as $N \to \infty$.

**Model.** $N$ individuals each occupy one of three cyclically ordered states $i \in \mathbb{Z}_3$ (indices are taken modulo 3). With $x = (x_0, x_1, x_2)$ the vector of state fractions on the grid $S_N = \{x \in \frac1N\mathbb{N}^3 : \sum_i x_i = 1\}$, each individual in state $i$ moves to state $i+1$ at rate $a + N x_{i+1}$ (spontaneous switching at rate $a \ge 0$ plus an extensive interaction with the next state); the generator is

$$L_N f(x) = N\sum_{i \in \mathbb{Z}_3} x_i(a + N x_{i+1})\big(f(x + u_i/N) - f(x)\big), \qquad u_i = v_{i+1} - v_i,$$

where $v_i$ is the vertex of the simplex whose $i$-th coordinate is $1$ and whose other coordinates are $0$. The grid lies in the simplex $S = \{x \in [0,1]^3 : \sum_i x_i = 1\}$, and $z(x) = x_0x_1x_2$.

**Invariant laws.** For $a > 0$ the chain is ergodic with product-form invariant law $\mu_{N,a}(x) = C_{N,a}\prod_i \Gamma(Nx_i + a)/\Gamma(Nx_i + 1)$ for $x \in S_N$, where $\Gamma$ is the Gamma function and $C_{N,a}$ is the normalising constant (the source credits this to earlier work). The symmetric Dirichlet law with density $\propto z(x)^{a-1}$ is the probability measure $\mu_a$ on $S$ with density $C_a\,z(x)^{a-1}$ with respect to Lebesgue measure on $S$, where $C_a$ is the normalising constant.

**Proposition.** Let $a > 0$. Regarded as atomic measures on $S$, the invariant laws $\mu_{N,a}$ form a sequence in $N$ which converges weakly to the symmetric Dirichlet law with density $\propto z(x)^{a-1}$ on the simplex.

## Depends on

- [Dirichlet distribution](../../../../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/dirichlet-distribution/dirichlet-law/dirichlet-measure.md)

## Proof depends on

- The limit $\Gamma(Nx + a)/\big(N^{a-1}\,\Gamma(Nx + 1)\big) \to x^{a-1}$ as $N \to \infty$, for $x > 0$ and $a > 0$ (the source cites Abramowitz and Stegun, 6.1.46).
- Dini's theorem: a monotone sequence of continuous functions on a compact set converging pointwise to a continuous function converges uniformly.
- The uniform probability measures on the grids $S_N$ converge weakly to the normalized Lebesgue measure on the simplex $S$ (proved in the source's appendix by a Riemann-sum argument).

## Sources

- Julien Barré, Bastien Fernandez and Grégoire Panel, "Slow-fast dynamics in stochastic Lotka–Volterra systems", *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 61 (2025), 1878–1896, <https://doi.org/10.1214/24-aihp1467>. Preprint version: arXiv:2205.04370v1 (2022), Proposition 2.1 (Section 2.1; proof in the appendix), <https://doi.org/10.48550/arXiv.2205.04370>.
