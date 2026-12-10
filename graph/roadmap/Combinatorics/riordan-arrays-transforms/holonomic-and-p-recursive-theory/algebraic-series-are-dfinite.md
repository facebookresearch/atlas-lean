# Every algebraic formal power series is D-finite

Every formal power series $y \in K[[x]]$ over a field $K$ of characteristic $0$ that is algebraic of degree $d \ge 1$ over $K(x)$ is D-finite of order at most $d$.

Let $K$ be a field of characteristic $0$ and let $y \in K[[x]]$ be algebraic over $K(x)$ of degree $d \ge 1$, meaning there exists an irreducible polynomial $P(x, Y) \in K[x, Y]$ of degree $d$ in $Y$ such that $P(x, y(x)) = 0$ in $K[[x]]$.

Because $\operatorname{char} K = 0$ and $P$ is irreducible over $K(x)$, the formal partial derivative $P_Y(x, Y) = \frac{\partial P}{\partial Y}(x, Y)$ has lower $Y$-degree than $P$ and is nonzero, so $P_Y(x, y(x)) \neq 0$ in the field $K(x, y) \subseteq K((x))$. Differentiating $P(x, y(x)) = 0$ with respect to $x$ yields

$$
y'(x) = -\frac{P_x(x, y(x))}{P_Y(x, y(x))} \in K(x, y).
$$

By induction on $m \in \mathbb{N}$, every higher derivative $y^{(m)}$ belongs to the $d$-dimensional $K(x)$-vector space $K(x, y) = \operatorname{span}_{K(x)}\{1, y, \dots, y^{d - 1}\}$. Therefore the $d + 1$ elements $y, y', \dots, y^{(d)}$ are linearly dependent over $K(x)$, and clearing denominators yields a nontrivial linear ODE $\sum_{j=0}^{d} p_j(x) y^{(j)}(x) = 0$ with $p_j \in K[x]$.

## Depends on

- [D-finite formal power series](d-finite-formal-power-series.md)

## Proof depends on

- [D-finite formal power series](d-finite-formal-power-series.md)

## Sources

- R. P. Stanley, "Differentiably finite power series," *European J. Combin.* 1 (1980), 175–188 (Theorem 2.1), <https://doi.org/10.1016/S0195-6698(80)80051-5>.
- R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999), Theorem 6.4.6 (§6.4), <https://doi.org/10.1017/CBO9780511609589>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 7 (§7.3), <https://doi.org/10.1007/978-3-7091-0445-3>.
