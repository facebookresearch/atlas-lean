# Initial-value uniqueness and finite zero-testing for P-recursive sequences

A P-recursive sequence annihilated by $\sum_{i=0}^d P_i(n) a_{n+i} = 0$ ($P_d \neq 0$) is uniquely determined by finitely many initial terms up to $N_0 + d - 1$, where $N_0$ exceeds all nonnegative integer roots of the leading polynomial $P_d$.

Let $K$ be a field of characteristic $0$, let $d \in \mathbb{N}$, and let $P_0, \dots, P_d \in K[n]$ with $P_d \neq 0$. Choose an integer $N_0 \in \mathbb{N}$ strictly greater than every nonnegative integer root of $P_d$ (for instance, $N_0 = 0$ if $P_d$ has no roots in $\mathbb{N}$, or $N_0 = 1 + \max\{m \in \mathbb{N} : P_d(m) = 0\}$ otherwise), so that $P_d(n) \neq 0$ for every integer $n \ge N_0$.

Suppose two sequences $(a_n)_{n \ge 0}$ and $(b_n)_{n \ge 0}$ over $K$ both satisfy

$$
\sum_{i=0}^{d} P_i(n)\, u_{n + i} = 0 \qquad \text{for all } n \ge 0.
$$

If $a_k = b_k$ for every integer $0 \le k < N_0 + d$, then $a_n = b_n$ for every $n \in \mathbb{N}$. Indeed, setting $w_n = a_n - b_n$, strong induction on $n \ge N_0$ gives $P_d(n) w_{n + d} = -\sum_{i=0}^{d - 1} P_i(n) w_{n + i} = 0$, whence $w_{n + d} = 0$ because $P_d(n) \neq 0$. Note that omitting the root threshold $N_0$ invalidates uniqueness: when $P_d(m) = 0$ for some $m \in \mathbb{N}$, the value $a_{m + d}$ is unconstrained by the recurrence at $n = m$.

## Depends on

- [P-recursive sequence over a field of characteristic zero](p-recursive-sequence-over-field.md)

## Proof depends on

- [P-recursive sequence over a field of characteristic zero](p-recursive-sequence-over-field.md)

## Sources

- D. Zeilberger, "A holonomic systems approach to special functions identities," *J. Comput. Appl. Math.* 32 (1990), 321–368 (§1, holonomic identity proving by initial checks), <https://doi.org/10.1016/0377-0427(90)90042-X>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 7 (§7.1), <https://doi.org/10.1007/978-3-7091-0445-3>.
