# Interior optimal alleviation under Inada-type cost conditions

In the setting of [optimal partial alleviation](optimal-partial-alleviation-and-kuhn-tucker-conditions.md), with $F(p) = \log(1 + \sum_j p_j B_j) - \sum_j k_j(p_j)$ on $[0, 1]^N$, suppose that for every catastrophe type $j$:

- $B_j > 0$;
- $k_j$ is convex and continuous on $[0, 1]$ and differentiable on $[0, 1)$, with right derivative $k_j'(0) = 0$ and $k_j'(p) \to +\infty$ as $p \uparrow 1$.

**Theorem.**

1. Every maximizer $p^\ast$ of $F$ over $[0, 1]^N$ satisfies $0 < p^\ast_j < 1$ and

    $$
    \frac{B_j}{k_j'(p^\ast_j)} = 1 + \sum_{i=1}^N p^\ast_i B_i \qquad \text{for every } j.
    $$

2. Suppose moreover that every $\tau_j$ is differentiable on $[0, 1)$ with $\tau_j \ge 0$ and $\tau_j(0) = 0$, and put $V(p) = (1 + \sum_j p_j B_j)/\prod_j (1 + K_j(p_j))$, so that $V(0) = 1$. If a maximizer $p^\ast$ does strictly better than no alleviation, $V(p^\ast) > V(0)$, then $B_j > K_j'(p^\ast_j)$ for every $j$.

**Proof.** Fix a maximizer $p^\ast$ and a type $j$. With the other coordinates fixed at $p^\ast$, put $c = \sum_{i \ne j} p^\ast_i B_i \ge 0$ and $\phi(s) = \log(1 + c + sB_j) - k_j(s)$ for $s \in [0, 1]$, so that $s = p^\ast_j$ maximizes $\phi$ on $[0, 1]$.

*$p^\ast_j > 0$.* The right derivative of $\phi$ at $0$ is $B_j/(1 + c) - k_j'(0) = B_j/(1 + c) > 0$. So $(\phi(s) - \phi(0))/s > 0$ for all small $s > 0$, and $\phi(s) > \phi(0)$; hence $0$ does not maximize $\phi$.

*$p^\ast_j < 1$.* Let $s \in [0, 1)$. Since $k_j$ is convex and differentiable at $s$, for $t \in (0, 1]$ we have $k_j(s + t(1 - s)) \le (1 - t) k_j(s) + t k_j(1)$, so $\big(k_j(s + t(1-s)) - k_j(s)\big)/t \le k_j(1) - k_j(s)$. Letting $t \downarrow 0$ gives $(1 - s)\, k_j'(s) \le k_j(1) - k_j(s)$. Also

$$
\log(1 + c + B_j) - \log(1 + c + sB_j) = \log\big(1 + (1-s)B_j/(1 + c + sB_j)\big) \le (1 - s) B_j,
$$

since $\log(1 + x) \le x$ for $x \ge 0$. Hence

$$
\phi(1) - \phi(s) \le (1 - s)\big(B_j - k_j'(s)\big),
$$

which is negative once $s$ is close enough to $1$ that $k_j'(s) > B_j$. Then $\phi(s) > \phi(1)$, so $1$ does not maximize $\phi$.

*The first-order condition.* As $0 < p^\ast_j < 1$ and $\phi$ is differentiable at $p^\ast_j$, the difference quotients of $\phi$ at $p^\ast_j$ are $\le 0$ from the right and $\ge 0$ from the left, as in the necessity part of [optimal partial alleviation](optimal-partial-alleviation-and-kuhn-tucker-conditions.md). So $\phi'(p^\ast_j) = 0$, that is,

$$
\frac{B_j}{1 + \sum_i p^\ast_i B_i} = k_j'(p^\ast_j).
$$

The left side is positive, so $k_j'(p^\ast_j) > 0$, and dividing gives the stated identity.

*Part 2.* Here $K_j \ge 0$ and $K_j(0) = 0$, and $K_j$ is differentiable on $[0, 1)$ with $k_j' = K_j'/(1 + K_j)$. The assumption $V(p^\ast) > V(0) = 1$ says $1 + \sum_i p^\ast_i B_i > \prod_i (1 + K_i(p^\ast_i))$. Every factor of the product is at least $1$, so the right side is at least $1 + K_j(p^\ast_j)$. By part 1,

$$
B_j = k_j'(p^\ast_j)\Big(1 + \sum_i p^\ast_i B_i\Big) = K_j'(p^\ast_j)\, \frac{1 + \sum_i p^\ast_i B_i}{1 + K_j(p^\ast_j)},
$$

where $K_j'(p^\ast_j) = k_j'(p^\ast_j)(1 + K_j(p^\ast_j)) > 0$ and the fraction exceeds $1$. Hence $B_j > K_j'(p^\ast_j)$.

In the naive problem of maximizing $\sum_j B_j(p_j) - \sum_j K_j(p_j)$, the interior condition would be $B_j = K_j'(p_j)$. Part 2 says that when several catastrophes are present, every catastrophe faces a higher hurdle before its alleviation is increased.

## Depends on

- [Optimal partial alleviation: the Kuhn–Tucker conditions](optimal-partial-alleviation-and-kuhn-tucker-conditions.md)

## Proof depends on

None.

## Sources

- I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of Scylla and Charybdis", *American Economic Review* 105(10):2947–2985, 2015, <https://doi.org/10.1257/aer.20140806>; author's final accepted version (LSE Research Online), Section IV.A.2, "Alternative 1: Inada-type conditions on $k_i(p)$": the conditions $k_j'(0) = 0$ and $k_j'(1) = \infty$, condition (21), the inequality $1 + \sum_i p_i B_i > \prod_j (1 + K_j(p_j))$ when averting is optimal, $k_j' = K_j'/(1 + K_j)$, footnote 14 and the comparison with the naive problem (accepted manuscript, PDF page 26, printed page 24). The source's $k_j'(1) = \infty$ is read here as $k_j'(p) \to \infty$ as $p \uparrow 1$, its "optimal to avert at least one catastrophe" as $V(p^\ast) > V(0)$, and its exclusion of corner solutions uses $B_j > 0$, which is stated explicitly.
