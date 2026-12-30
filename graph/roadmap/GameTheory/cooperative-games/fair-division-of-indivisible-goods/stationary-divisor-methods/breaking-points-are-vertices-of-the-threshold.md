# Breaking points are vertices of the threshold

Let $(p, H)$ be an apportionment instance with $n \ge 1$ states and let $\tau$ be a breaking point of $(p, H)$ with $0 < \tau < 1$. Then $\tau$ is a vertex of the threshold $\lambda_H$, and $f(p, H; \tau)$ has at least two elements. Conversely, if the populations $p_1, \dots, p_n$ are pairwise distinct, every $\delta \in (0, 1)$ for which $f(p, H; \delta)$ has at least two elements is a breaking point of $(p, H)$.

## Remarks

The source states Proposition 2 for $\tau \in [0, 1]$ (Section 3.6, p. 9); the statement above takes $0 < \tau < 1$.

Here a vertex is a point where two different seat lines meet on the threshold, which need not be a point where $\lambda_H$ changes slope. For example, for $p = (1, 3, 5)$ and $H = 5$, the seat lines $\ell_{1,0}$, $\ell_{2,1}$ and $\ell_{3,2}$ all pass through $(1/2, 1/2)$, $\lambda_5$ follows $\ell_{2,1}$ on both sides of $1/2$, and the output changes from $(1, 2, 2)$ to $(0, 2, 3)$ there.

## Proof sketch

Near an interior breaking point $\tau$ the output is constant on one side of $\tau$, say on $(\tau - \varepsilon, \tau)$, and differs at $\tau$ (the other case is symmetric). Every output on the left is still an output at $\tau$, by continuity of the seat lines and of $\lambda_H$ in the seat-line characterization, so some $x' \in f(p, H; \tau)$ is not an output on the left. For a left output $x$, some state $i$ has $x'_i > x_i$, because both vectors sum to $H$; put $\ell' = \ell_{i,x'_i - 1}$. The seat-line characterization for $x$ on the left gives $\ell' \ge \ell_{i,x_i} \ge \lambda_H$ there, and for $x'$ at $\tau$ it gives $\ell'(\tau) \le \lambda_H(\tau)$; by continuity $\ell'(\tau) = \lambda_H(\tau)$. On some interval $(\tau - \varepsilon', \tau)$ the threshold follows a single seat line $\ell^*$, which also passes through $(\tau, \lambda_H(\tau))$. If $\ell' > \lambda_H$ at points arbitrarily close to $\tau$ on the left, then $\ell'$ differs from $\ell^*$ as a function, and $\tau$ is a vertex. Otherwise $\ell' = \lambda_H$ on a left interval. As $x'$ is not an output there, one of the finitely many conditions of the characterization fails for $x'$ at points arbitrarily close to $\tau$: either $\ell_{j,x'_j - 1} > \lambda_H$ there, which forces $j \ne i$, or $\ell_{j,x'_j} < \lambda_H$ there. That condition holds at $\tau$, since $x'$ is an output at $\tau$, so by continuity the line in it takes the value $\lambda_H(\tau)$ at $\tau$; at those points it differs from $\lambda_H = \ell'$, so it differs from $\ell'$ as a function, and $\tau$ is a vertex. In either case $x \ne x'$ are both outputs at $\tau$. For the converse, two outputs at $\delta$ force more than $H$ seat lines to be at most $\lambda_H(\delta)$; with distinct populations the seat lines through $(\delta, \lambda_H(\delta))$ have distinct slopes, and the steepest of them belongs to every output just left of $\delta$ and to none just right, so the output changes at $\delta$.

## Depends on

- [Apportionment instance](apportionment-instance.md)
- [δ-divisor method](delta-divisor-method.md)
- [Breaking points](breaking-points.md)
- [Seat lines and the threshold of an apportionment instance](seat-lines-and-the-threshold-of-an-apportionment-instance.md)

## Proof depends on

- [Seat-line characterization of the outputs of a stationary divisor method](seat-line-characterization-of-delta-divisor-outputs.md)
- [Outputs of stationary divisor methods form intervals in δ](stationary-divisor-outputs-are-intervals-in-delta.md)

## Sources

- J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo, "New Combinatorial Insights for Monotone Apportionment", *Mathematics of Operations Research*, published online 14 October 2025 (Articles in Advance), <https://doi.org/10.1287/moor.2024.0817>; published version, on J. Correa's page: <http://dii.uchile.cl/~jcorrea/papers/Journals/2025CCSTV.pdf>. Section 3.6: Proposition 2 and its proof; Definition 1 in Section 3.1.
