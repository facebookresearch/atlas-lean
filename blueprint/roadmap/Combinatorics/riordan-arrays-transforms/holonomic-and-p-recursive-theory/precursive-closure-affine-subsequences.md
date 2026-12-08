# Closure of P-recursive sequences under affine subsequences and interlacing

Every arithmetic-progression subsequence $(a_{qn + r})_{n \ge 0}$ ($q \ge 1$, $r \ge 0$) of a P-recursive sequence is P-recursive of order at most $d$, and interlacing finitely many P-recursive sequences yields a P-recursive sequence.

Let $K$ be a field of characteristic $0$.

1. **Affine subsequences:** Let $(a_n)_{n \ge 0}$ be a P-recursive sequence over $K$ satisfying a nontrivial recurrence of order $d$ with leading polynomial $P_d(n) \neq 0$, and let $q \in \mathbb{Z}_{>0}$ and $r \in \mathbb{N}$. Choose $N_0 \in \mathbb{N}$ such that $P_d(m) \neq 0$ for all integers $m \ge q N_0 + r$. For every $n \ge N_0$ and every $k \in \mathbb{N}$, iterative reduction via the recurrence expresses $a_{q(n + k) + r}$ as a $K(n)$-linear combination of the $d$ terms $a_{q n + r}, a_{q n + r + 1}, \dots, a_{q n + r + d - 1}$. Hence the $d + 1$ shifted terms $\{a_{q(n + k) + r} : 0 \le k \le d\}$ are linearly dependent over $K(n)$; clearing denominators and multiplying by $\prod_{j=0}^{N_0 - 1} (n - j)$ shows that $(a_{q n + r})_{n \ge 0}$ is P-recursive of order at most $d$.
2. **Interlacing:** Given $m \ge 1$ P-recursive sequences $a^{(0)}, \dots, a^{(m - 1)}$ over $K$, their $m$-fold interlacing $c_{m n + j} = a^{(j)}_n$ ($n \in \mathbb{N}$, $0 \le j < m$) has generating function $\sum_{j=0}^{m - 1} x^j A^{(j)}(x^m)$, which is D-finite by algebraic substitution ($x \mapsto x^m$) and sum/product closure, hence $(c_k)_{k \ge 0}$ is P-recursive by Stanley's equivalence.

## Depends on

- [P-recursive sequence over a field of characteristic zero](p-recursive-sequence-over-field.md)

## Proof depends on

- [P-recursive sequence over a field of characteristic zero](p-recursive-sequence-over-field.md)
- [Stanley's equivalence between D-finite power series and P-recursive sequences](stanley-dfinite-precursive-equivalence.md)
- [Effective closure of D-finite series under sum, product, derivative, and integral](dfinite-closure-sum-cauchy-derivative.md)
- [Closure of D-finite power series under algebraic substitution](dfinite-closure-algebraic-substitution.md)

## Sources

- R. P. Stanley, "Differentiably finite power series," *European J. Combin.* 1 (1980), 175–188 (§3), <https://doi.org/10.1016/S0195-6698(80)80051-5>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 7 (§7.3), <https://doi.org/10.1007/978-3-7091-0445-3>.
