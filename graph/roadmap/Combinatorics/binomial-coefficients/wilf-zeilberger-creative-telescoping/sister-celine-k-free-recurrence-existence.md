# Sister Celine's theorem on k-free recurrences for proper hypergeometric terms

Every proper hypergeometric term $F(n, k)$ satisfies a nontrivial $k$-free linear recurrence $\sum_{i=0}^{I^*} \sum_{j=0}^{J^*} a_{i,j}(n) F(n + i, k + j) = 0$ with polynomial coefficients $a_{i,j} \in K[n]$ and explicit shift bounds $I^*, J^*$ determined by its factorial slopes and polynomial degree.

Let $K$ be a field of characteristic $0$ and let

$$
F(n, k) = P(n, k)\, \frac{\prod_{s=1}^{u} (a_s n + b_s k + c_s)!}{\prod_{s=1}^{v} (u_s n + v_s k + w_s)!}\, \xi^k
$$

be a proper hypergeometric term over $K$ with $P \in K[n, k] \setminus \{0\}$. Set $A = \sum_{s=1}^{u} |a_s| + \sum_{s=1}^{v} |u_s|$ and $B = \sum_{s=1}^{u} |b_s| + \sum_{s=1}^{v} |v_s|$, and define the $n$-shift bound $I^*$ and $k$-shift bound $J^*$ by

$$
I^* = B = \sum_{s=1}^{u} |b_s| + \sum_{s=1}^{v} |v_s|, \qquad J^* = \max\bigl(0,\, 1 + \deg_k P + I^*(A - 1)\bigr).
$$

Then there exist polynomials $a_{i,j}(n) \in K[n]$ ($0 \le i \le I^*$, $0 \le j \le J^*$), not all identically zero, such that

$$
\sum_{i=0}^{I^*} \sum_{j=0}^{J^*} a_{i,j}(n)\, F(n + i, k + j) = 0
$$

holds at every $(n, k)$ where all shifted terms $F(n + i, k + j)$ are well-defined.

Indeed, factoring out the common factorial baseline across $0 \le i \le I^*$ and $0 \le j \le J^*$ reduces the left-hand side to a polynomial in $k$ over $K(n)$ of degree at most $D_k = \deg_k P + A I^* + B J^*$. Equating the $D_k + 1$ coefficients of $k^0, \dots, k^{D_k}$ to zero yields at most $\deg_k P + A B + B J^* + 1$ homogeneous linear equations over $K(n)$ in the $(I^* + 1)(J^* + 1) = B J^* + J^* + B + 1$ unknowns $a_{i,j}(n)$. Because $(I^* + 1)(J^* + 1) - (D_k + 1) = J^* - (\deg_k P + B(A - 1)) \ge 1$, the system has strictly more unknowns than equations, guaranteeing a nontrivial solution over $K(n)$ and, after clearing $n$-denominators, in $K[n]$.

## Depends on

- [Proper hypergeometric term](proper-hypergeometric-term.md)

## Proof depends on

- [Proper hypergeometric term](proper-hypergeometric-term.md)

## Sources

- M. C. Fasenmyer, "A note on pure recurrence relations," *Amer. Math. Monthly* 56 (1949), 14–17, <https://doi.org/10.1080/00029890.1949.11999324>.
- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities," *Invent. Math.* 108 (1992), 575–633 (Theorem 3.1), <https://doi.org/10.1007/BF02100618>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 4 (Theorem 4.4.1, §4.4), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
