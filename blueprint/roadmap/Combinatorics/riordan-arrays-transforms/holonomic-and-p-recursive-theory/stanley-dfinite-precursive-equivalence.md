# Stanley's equivalence between D-finite power series and P-recursive sequences

Over a field $K$ of characteristic $0$, a formal power series $y(x) = \sum_{n \ge 0} a_n x^n \in K[[x]]$ is D-finite if and only if its coefficient sequence $(a_n)_{n \ge 0}$ is P-recursive, with effective bidirectional translation of orders and degrees.

Let $K$ be a field of characteristic $0$ and let $y(x) = \sum_{n \ge 0} a_n x^n \in K[[x]]$. Then $y(x)$ is D-finite over $K$ if and only if $(a_n)_{n \ge 0}$ is P-recursive over $K$.

More precisely, writing the differential operator in monomial terms $x^k D_x^j$ and extracting the coefficient of $x^n$ via

$$
[x^n]\bigl(x^k D_x^j y(x)\bigr) = (n - k + j)^{\underline{j}}\, a_{n - k + j} \qquad (n \ge k),
$$

establishes an explicit correspondence:

1. **D-finite to P-recursive:** If $\sum_{j=0}^{r} p_j(x) y^{(j)}(x) = 0$ with $p_r \neq 0$ and $D = \max_{0 \le j \le r} \deg p_j$, then extracting $[x^{n + D}]$ yields a nontrivial homogeneous recurrence $\sum_{i=0}^{r + D} P_i(n)\, a_{n + i} = 0$ for all $n \ge 0$ with $\deg P_i \le r$.
2. **P-recursive to D-finite:** Conversely, if $\sum_{i=0}^{d} P_i(n)\, a_{n + i} = 0$ for all $n \ge 0$ with $P_d \neq 0$ and $m = \max_{0 \le i \le d} \deg P_i$, rewriting each $P_i(n)$ in the falling-factorial basis $\{(n + i)^{\underline{j}}\}_{0 \le j \le m}$ converts the recurrence into an inhomogeneous linear ODE $L(y) = q(x)$ with $L \in K[x]\langle D_x \rangle$ of order at most $m$ and a polynomial $q \in K[x]$ recording initial discrepancies. If $q = 0$, $L$ already annihilates $y$ at order at most $m$; if $q \neq 0$, applying the first-order polynomial operator $q(x) D_x - q'(x)$ yields the homogeneous linear ODE $(q(x) D_x - q'(x)) L(y) = 0$ in $K[x]\langle D_x \rangle$ of order at most $m + 1$.

## Depends on

- [D-finite formal power series](d-finite-formal-power-series.md)
- [P-recursive sequence over a field of characteristic zero](p-recursive-sequence-over-field.md)

## Proof depends on

- [D-finite formal power series](d-finite-formal-power-series.md)
- [P-recursive sequence over a field of characteristic zero](p-recursive-sequence-over-field.md)

## Sources

- R. P. Stanley, "Differentiably finite power series," *European J. Combin.* 1 (1980), 175–188 (Theorem 1.5), <https://doi.org/10.1016/S0195-6698(80)80051-5>.
- R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999), Proposition 6.4.3 (§6.4), <https://doi.org/10.1017/CBO9780511609589>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 7 (§7.1–§7.2), <https://doi.org/10.1007/978-3-7091-0445-3>.
