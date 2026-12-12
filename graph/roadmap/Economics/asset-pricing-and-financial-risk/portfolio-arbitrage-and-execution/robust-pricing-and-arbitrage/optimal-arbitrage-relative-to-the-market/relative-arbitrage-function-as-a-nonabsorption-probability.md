# The relative arbitrage function as a nonabsorption probability

In the [Markovian equity market and optimal relative arbitrage](markovian-equity-market-and-optimal-relative-arbitrage.md), assume the nondegeneracy condition of the [one-horizon result](relative-arbitrage-exists-on-every-horizon-once-on-one.md), and assume that the diffusion $Y$ with generator $\hat L$, that is

$$dY_i(t) = Y_i(t)\Big(\sum_j \frac{Y_j(t)a_{ij}(Y(t))}{Y_1(t) + \cdots + Y_n(t)}\,dt + \sum_k s_{ik}(Y(t))\,dW_k(t)\Big),$$

has a weak solution with values in $[0, \infty)^n \setminus \{0\}$, unique in distribution, with law $Q_y$ from $Y(0) = y$. Let $\mathcal T = \inf\{t \ge 0 : Y(t) \in \partial[0, \infty)^n\}$. Then $U(T, x) = Q_x(\mathcal T > T)$ for all $(T, x) \in (0, \infty) \times (0, \infty)^n$. Consequently, under $P_x$ the supermartingale $Z \cdot (X_1 + \cdots + X_n)$ is a martingale if and only if $Q_x(\mathcal T < \infty) = 0$, and a strict local martingale on every horizon $[0, T]$ if and only if $Q_x(\mathcal T < \infty) > 0$.

## Depends on

- [Markovian equity market and optimal relative arbitrage](markovian-equity-market-and-optimal-relative-arbitrage.md)

## Proof depends on

- [The relative arbitrage function is the minimal solution of a parabolic inequality](relative-arbitrage-function-is-the-minimal-solution-of-a-parabolic-inequality.md)

## Proof route

The function $(T, x) \mapsto Q_x(\mathcal T > T)$ is space–time harmonic for $Y$ on the open orthant, so it solves $\partial_\tau V = \hat LV$ with $V(0, \cdot) = 1$; by minimality, $U \le Q_\cdot(\mathcal T > \cdot)$. Conversely, for any admissible $V$ in the minimality statement, $V(T - t, Y(t))1_{\{\mathcal T > t\}}$ is a nonnegative $Q_x$-supermartingale, which gives $V(T, x) \ge Q_x(\mathcal T > T)$, and the minimality proof shows $U$ is admissible.

## Sources

- D. Fernholz and I. Karatzas, "On optimal arbitrage", *The Annals of Applied Probability* 20(4):1179–1204, 2010, <https://doi.org/10.1214/09-AAP642>, read from the IMS electronic reprint arXiv:1010.4987v1, which differs from the original only in pagination and typographic detail: Section 9.3, Assumption F, (9.20)–(9.21), Theorem 2 with its proof, and the Corollary after it.
