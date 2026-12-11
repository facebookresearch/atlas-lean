# Finite-time convergence and clustering in Hegselmann–Krause dynamics

Every trajectory of the $n$-agent synchronous Hegselmann–Krause model in $\mathbb{R}^d$ ($n, d \ge 1$, $\varepsilon > 0$) terminates in finitely many steps at a frozen opinion profile whose distinct opinion values are pairwise separated by strictly more than $\varepsilon$. In dimension $d = 1$, termination occurs in $O(n^3)$ steps.

## Statement

Let $n \ge 1$, $d \ge 1$, $\varepsilon > 0$, and let $(x(t))_{t \ge 0}$ be any trajectory of the synchronous Hegselmann–Krause dynamics on $(\mathbb{R}^d)^n$.

1. (**Finite-time termination and $\varepsilon$-separated clustering.**) There exists a finite time $T < \infty$ (depending on $n$ and $d$, independent of the initial profile $x(0)$) such that $x(t) = x(T)$ for all $t \ge T$. Moreover, the frozen limit profile $x^* = x(T)$ partitions $\{1, \dots, n\}$ into clusters on which opinions coincide, and any two distinct cluster values $u \ne v$ satisfy

    $$
    \|u - v\|_2 > \varepsilon.
    $$

2. (**Polynomial termination time in one dimension.**) When $d = 1$, every trajectory reaches its frozen profile in $T = O(n^3)$ steps (and in general dimension $d \ge 1$, in polynomially many steps $T = O(n^{10} d^2)$ as proved by Bhattacharyya, Braverman, Chazelle, and Nguyen).

## Proof idea

By the quadratic energy dissipation lemma, the total squared displacement over all $t \ge 0$ is at most $\frac{1}{4} n(n - 1)\varepsilon^2$. In any dimension $d \ge 1$, Bhattacharyya, Braverman, Chazelle, and Nguyen show that every non-frozen configuration forces a quantitative energy drop over a polynomial block of steps, giving finite-time termination in $O(n^3)$ steps for $d = 1$ and $O(n^{10} d^2)$ steps for general $d \ge 1$. At any frozen profile $x^*$, distinct cluster values must lie at distance strictly greater than $\varepsilon$: otherwise, on any non-singleton connected component $C$ of the interaction graph $G(x^*)$, pick a unit vector $a \in \mathbb{R}^d$ along which $a \cdot x_i^*$ is nonconstant on $C$; some $j \in C$ maximizing $a \cdot x_j^*$ on $C$ has a neighbor $k \in N_j(x^*)$ with $a \cdot x_k^* < a \cdot x_j^*$ while every $m \in N_j(x^*)$ has $a \cdot x_m^* \le a \cdot x_j^*$, forcing $a \cdot x_j' < a \cdot x_j^*$ and contradicting stationarity.

## Depends on

- [Hegselmann–Krause bounded-confidence opinion model](hegselmann-krause-bounded-confidence-model.md)
- [Order preservation and convex-hull contraction in Hegselmann–Krause dynamics](hegselmann-krause-order-preservation-and-convex-hull.md)
- [Quadratic energy dissipation in Hegselmann–Krause dynamics](hegselmann-krause-energy-lyapunov-monotonicity.md)

## Proof depends on

- [Order preservation and convex-hull contraction in Hegselmann–Krause dynamics](hegselmann-krause-order-preservation-and-convex-hull.md)
- [Quadratic energy dissipation in Hegselmann–Krause dynamics](hegselmann-krause-energy-lyapunov-monotonicity.md)

## Sources

- A. Bhattacharyya, M. Braverman, B. Chazelle, and H. L. Nguyen, ["On the convergence of the Hegselmann–Krause system"](https://doi.org/10.1145/2422436.2422446), *Proceedings of the 4th Conference on Innovations in Theoretical Computer Science (ITCS 2013)*, ACM, 2013, pp. 61–66, Theorem 3.1 ($O(n^3)$ bound in $d = 1$) and Theorem 4.4 ($O(n^{10} d^2)$ bound in $\mathbb{R}^d$).
- V. D. Blondel, J. M. Hendrickx, and J. N. Tsitsiklis, ["On Krause's multi-agent consensus model with state-dependent connectivity"](https://doi.org/10.1109/TAC.2009.2024564), *IEEE Transactions on Automatic Control* 54 (2009), no. 11, 2586–2597 (finite-time convergence analysis of bounded-confidence opinion dynamics).
- A. Nedić and B. Touri, "Multi-dimensional Hegselmann–Krause dynamics", *Proceedings of the 51st IEEE Conference on Decision and Control (CDC 2012)*, IEEE, 2012, pp. 68–73, Theorem 1.
