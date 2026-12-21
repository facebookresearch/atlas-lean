# Sister Celine's recurrence theorem for definite hypergeometric sums

Summing a $k$-free recurrence over $k \in \mathbb{Z}$ for a compactly supported proper hypergeometric term produces a homogeneous linear recurrence with polynomial coefficients for $S(n) = \sum_{k \in \mathbb{Z}} F(n, k)$.

Let $K$ be a field of characteristic $0$ and let $F(n, k)$ be a proper hypergeometric term over $K$ such that for every $n \ge 0$, $F(n, k) = 0$ for all but finitely many $k \in \mathbb{Z}$, and define $S(n) = \sum_{k \in \mathbb{Z}} F(n, k)$.

1. **Direct summation:** If $a_{i,j} \in K[n]$ ($0 \le i \le I$, $0 \le j \le J$) satisfy the $k$-free recurrence $\sum_{i=0}^{I} \sum_{j=0}^{J} a_{i,j}(n) F(n + i, k + j) = 0$ for all $n \ge 0$ and $k \in \mathbb{Z}$, then summing over $k \in \mathbb{Z}$ and using shift-invariance $\sum_{k \in \mathbb{Z}} F(n + i, k + j) = S(n + i)$ yields

$$
\sum_{i=0}^{I} c_i(n)\, S(n + i) = 0, \qquad c_i(n) = \sum_{j=0}^{J} a_{i,j}(n) \in K[n].
$$

2. **Nontriviality via $(S_k - 1)$-factorization:** Writing the $k$-free operator as $P(n, S_n, S_k) = \sum_{i,j} a_{i,j}(n) S_n^i S_k^j$, if all $c_i(n) = P_i(n, 1)$ vanish identically then $S_k - 1$ divides $P(n, S_n, S_k)$ in $K[n][S_n, S_k]$. Writing $P(n, S_n, S_k) = (S_k - 1)^m Q(n, S_n, S_k)$ with $m \ge 0$ maximal and $Q(n, S_n, 1) \neq 0$, compact support in $k$ implies $Q(n, S_n, S_k) F(n, k) = 0$ identically (since the kernel of $\Delta_k$ on finitely supported sequences in $k$ is $0$), and summing $Q$ over $k \in \mathbb{Z}$ produces a **nonzero** homogeneous recurrence $Q(n, S_n, 1) S(n) = 0$.

## Depends on

- [Sister Celine's theorem on k-free recurrences for proper hypergeometric terms](sister-celine-k-free-recurrence-existence.md)

## Proof depends on

- [Sister Celine's theorem on k-free recurrences for proper hypergeometric terms](sister-celine-k-free-recurrence-existence.md)

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities," *Invent. Math.* 108 (1992), 575–633 (§3.3, Theorems 3.2B and 3.2C), <https://doi.org/10.1007/BF02100618>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 4 (§4.3–§4.4), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
