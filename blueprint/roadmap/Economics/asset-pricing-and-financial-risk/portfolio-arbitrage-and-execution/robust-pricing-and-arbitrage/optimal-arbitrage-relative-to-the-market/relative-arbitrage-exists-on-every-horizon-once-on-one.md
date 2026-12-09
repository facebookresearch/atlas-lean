# Relative arbitrage on one horizon gives it on every horizon

In the [Markovian equity market and optimal relative arbitrage](markovian-equity-market-and-optimal-relative-arbitrage.md), suppose that for every compact $K \subset (0, \infty)^n$ there is $\varepsilon_K > 0$ with $\sum_{i,j} a_{ij}(z)\xi_i\xi_j \ge \varepsilon_K\|\xi\|^2$ for all $z \in K$ and $\xi \in \mathbb R^n$. If $U(T, x) < 1$ for some $T \in (0, \infty)$ and some $x \in (0, \infty)^n$, then $U(T, x) < 1$ for all $(T, x) \in (0, \infty) \times (0, \infty)^n$.

## Depends on

- [Markovian equity market and optimal relative arbitrage](markovian-equity-market-and-optimal-relative-arbitrage.md)

## Proof route

$U \le 1$ solves the parabolic equation $\partial_\tau U = \hat LU$, which is uniformly parabolic with bounded continuous coefficients on cylinders over compact subsets of the open orthant. If $U = 1$ at an interior point of such a cylinder, the strong maximum principle forces $U = 1$ on the earlier part of the cylinder. Connecting points by such cylinders and using the Markov property of $(X_1 + \cdots + X_n)Z$ shows that the set of horizons with $U(\tau, \cdot) = 1$ somewhere is empty once $U(T, \cdot) < 1$ everywhere for one $T$, and a further application of the maximum principle reduces the case of a single point $x$ to that one.

## Sources

- D. Fernholz and I. Karatzas, "On optimal arbitrage", *The Annals of Applied Probability* 20(4):1179–1204, 2010, <https://doi.org/10.1214/09-AAP642>, read from the IMS electronic reprint arXiv:1010.4987v1, which differs from the original only in pagination and typographic detail: Section 9.2, Proposition 2 with its proof, including the final step credited there to J. Ruf.
