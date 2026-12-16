# The relative arbitrage function is the minimal solution of a parabolic inequality

In the [Markovian equity market and optimal relative arbitrage](markovian-equity-market-and-optimal-relative-arbitrage.md), $U$ is the smallest nonnegative continuous function on $[0, \infty) \times (0, \infty)^n$ that is of class $C^{1,2}$ on $(0, \infty) \times (0, \infty)^n$, equals $1$ at $\tau = 0$, and satisfies

$$\frac{\partial U}{\partial \tau}(\tau, x) \ge \hat LU(\tau, x), \qquad (\tau, x) \in (0, \infty) \times (0, \infty)^n.$$

## Depends on

- [Markovian equity market and optimal relative arbitrage](markovian-equity-market-and-optimal-relative-arbitrage.md)

## Proof route

Since $U = G/g$, the Cauchy problem for $G$ in the standing assumptions translates into $\partial_\tau U = \hat LU$ with $U(0, \cdot) = 1$, so $U$ belongs to the class. For any other such function $\tilde U$, Itô's formula and the inequality make $(X_1 + \cdots + X_n)(t)Z(t)\tilde U(T - t, X(t))$, $0 \le t \le T$, a nonnegative local supermartingale, hence a supermartingale. Comparing its values at $0$ and $T$, with $\tilde U(0, \cdot) = 1$, gives $\tilde U(T, x) \ge U(T, x)$.

## Sources

- D. Fernholz and I. Karatzas, "On optimal arbitrage", *The Annals of Applied Probability* 20(4):1179–1204, 2010, <https://doi.org/10.1214/09-AAP642>, read from the IMS electronic reprint arXiv:1010.4987v1, which differs from the original only in pagination and typographic detail: Section 9, (9.8)–(9.10) and Theorem 1 with its proof.
