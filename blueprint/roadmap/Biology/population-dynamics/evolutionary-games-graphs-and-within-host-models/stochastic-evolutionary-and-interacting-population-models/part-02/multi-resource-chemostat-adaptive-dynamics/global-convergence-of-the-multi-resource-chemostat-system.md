# Global convergence of the multi-resource chemostat system

Let $\mathcal X$ be a compact subset of a real normed vector space $E$ (the source takes $\mathcal X \subset \mathbb R^\ell$). Let $d : E \to \mathbb R$ and $\eta_1, \dots, \eta_r : E \to \mathbb R$ be of class $C^2$ on $\mathcal X$ and positive there, and let $g_1, \dots, g_r > 0$. For traits $x_1, \dots, x_n \in \mathcal X$, consumer densities $u_i$ and resource concentrations $R_k$, the **chemostat system** is

$$\dot u_i = u_i\Big(-d(x_i) + \sum_{k=1}^r \eta_k(x_i) R_k\Big), \qquad \dot R_k = g_k - R_k\Big(1 + \sum_{j=1}^n \eta_k(x_j) u_j\Big).$$

Assume:

- (3.1) $\sum_k \eta_k(x) g_k > d(x)$ for every $x \in \mathcal X$;
- (3.2) for every $m$ and distinct $y_1, \dots, y_m \in \mathcal X$, the system $d(y_i) = \sum_k \eta_k(y_i) g_k / (1 + \sum_j \eta_k(y_j) u_j)$, $1 \le i \le m$, has at most one solution $u \in \mathbb R_+^m$.

**Theorem.** Under (3.1) and (3.2), for every $n \ge 1$ and distinct $x_1, \dots, x_n \in \mathcal X$ there is a nonnegative equilibrium $(\bar u, \bar R) \in \mathbb R_+^{n+r}$ such that:

1. for every $i$ with $\bar u_i = 0$, the saturation condition $-d(x_i) + \sum_{k=1}^r \eta_k(x_i) \bar R_k \le 0$ holds;
2. $(\bar u, \bar R)$ is the only nonnegative equilibrium satisfying this saturation condition;
3. every solution $(u(t), R(t))$ on $[0, \infty)$, with one-sided derivative at $t = 0$, such that $u_i(0) > 0$ for every $i$ and $R(0) \ge 0$, converges to $(\bar u, \bar R)$ as $t \to \infty$.

Moreover, every nonnegative equilibrium $(\bar u, \bar R)$ has $\bar R_k = g_k / (1 + \sum_j \eta_k(x_j)\bar u_j)$ for every $k$.

## Remarks

The source's claims beyond the statement above.

- On (3.1) (arXiv v1, p. 12): "Assumption (3.1) means that when resources are maximal the population process is supercritical."
- Proposition 3.1 (arXiv v1, pp. 12–13): "(i) Assumption (3.2) is satisfied as soon as: For all distinct $x_1, \cdots, x_{r+1} \in \mathcal X$, the vectors [the columns $(\eta_1(x_i))_i, \dots, (\eta_r(x_i))_i, (d(x_i))_i$, $i \le r+1$] are linearly independent, and for all distinct $x_1, \ldots, x_r$, the vectors [the columns $(\eta_1(x_i))_i, \dots, (\eta_r(x_i))_i$, $i \le r$] are also linearly independent. (ii) Conversely, Assumption (3.2) implies that, for all distinct $x_1, \ldots, x_n$ such that (3.3) admits a solution with all positive coordinates, the vectors [the columns $(\eta_1(x_i))_i, \dots, (\eta_r(x_i))_i$, $i \le n$] are linearly independent. In particular, (3.3) admits no solution in $(0, +\infty)^n$ if $n > r$."

## Sources

- N. Champagnat, P.-E. Jabin and S. Méléard, Adaptation in a stochastic multi-resources chemostat model, *Journal de Mathématiques Pures et Appliquées* 101(6) (2014), 755–788, <https://doi.org/10.1016/j.matpur.2013.10.003>. Numbering as in the preprint arXiv:1302.0552v1 (2013): system (2.11), p. 11; assumptions (3.1) and (3.2), p. 12; Proposition 3.1, pp. 12–13; Theorem 3.2, p. 14. <https://arxiv.org/abs/1302.0552v1>
