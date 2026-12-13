# Counting good outcomes of Shor period finding

Let $N \ge 2$, let $x$ be a unit modulo $N$ of order $r$, and let $q = 2^L$ with $N^2 \le q < 2N^2$. Fix $c_0 > 0$ and, for each $d$ with $0 \le d < r$ and $\gcd(d, r) = 1$, an outcome $c_d \in \{0, \dots, q - 1\}$ with $\lvert r c_d - d q \rvert \le r/2$. Call $c \in \{0, \dots, q - 1\}$ *good* if $\lvert r c - d q \rvert \le r/2$ for some $d$ with $0 \le d < r$ and $\gcd(d, r) = 1$. Let $p(c, y) \ge 0$ be weights on the outcomes $(c, y)$ with $c \in \{0, \dots, q - 1\}$ and $y \in \mathbb{Z}/N$, not necessarily probabilities. If $p(c_d, x^k \bmod N) \ge c_0/r^2$ for every such $d$ and every $0 \le k < r$, then

$$
\sum_{c \text{ good}} \ \sum_{y \in \mathbb{Z}/N} p(c, y) \ \ge\ \frac{c_0\, \varphi(r)}{r}.
$$

## Related topics

- [Shor period finding: outcome distribution and order recovery](shor-period-finding-outcome-distribution-and-order-recovery.md)

## Sources

- P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a quantum computer*, SIAM J. Computing 26(5) (1997); arXiv:quant-ph/9508027, Section 5 (for sufficiently large $n$, each state $\lvert c, x^k \rangle$ with $\lvert rc - dq \rvert \le r/2$ is observed with probability at least $1/(3r^2)$; the count of such states). <https://arxiv.org/abs/quant-ph/9508027>
