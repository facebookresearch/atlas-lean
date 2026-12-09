# Closure of D-finite power series under algebraic substitution

If $f \in K[[x]]$ is D-finite of order $r$ and $g \in K[[x]]$ is algebraic of degree $d$ over $K(x)$ with constant term $g(0) = 0$, then the formal composition $f(g(x)) \in K[[x]]$ is D-finite of order at most $r d$.

Let $K$ be a field of characteristic $0$. Suppose $f \in K[[x]]$ is D-finite of order $r$ (satisfying $\sum_{j=0}^{r} p_j(x) f^{(j)}(x) = 0$ with $p_r \neq 0$), and suppose $g \in K[[x]]$ is algebraic of degree $d \ge 1$ over $K(x)$ with zero constant term $g(0) = 0$ (so that formal power-series substitution $f(g(x)) \in K[[x]]$ is well-defined).

If $g = 0$, then $f(g(x)) = f(0)$ is constant and D-finite of order at most $1$. Assume $g \neq 0$; because $g$ is a nonconstant power series with $g(0) = 0$, $g$ is transcendental over $K$ in $K((x))$, so polynomial substitution $Y \mapsto g$ is injective on $K[Y]$ and $p_r(g(x)) \neq 0$ in $K[[x]]$. Writing $E = K(x, g) \subseteq K((x))$, one has $[E : K(x)] = d$ and $g' \in E$ because $g$ is algebraic over $K(x)$. By the chain rule for formal power series,

$$
D_x\bigl(f^{(j)}(g(x))\bigr) = g'(x)\, f^{(j + 1)}(g(x)),
$$

and $f^{(r)}(g(x)) = -\sum_{j=0}^{r - 1} \frac{p_j(g(x))}{p_r(g(x))}\, f^{(j)}(g(x))$ lies in the $E$-span of $\{f(g), f'(g), \dots, f^{(r - 1)}(g)\}$. By induction, every derivative $D_x^m(f(g(x)))$ lies in the $E$-vector space $\operatorname{span}_E\{f^{(j)}(g(x)) : 0 \le j < r\}$, which has $K(x)$-dimension at most $r d$. Hence $f(g(x))$ is D-finite of order at most $r d$.

## Depends on

- [D-finite formal power series](d-finite-formal-power-series.md)
- [Every algebraic formal power series is D-finite](algebraic-series-are-dfinite.md)

## Proof depends on

- [D-finite formal power series](d-finite-formal-power-series.md)
- [Every algebraic formal power series is D-finite](algebraic-series-are-dfinite.md)
- [Chain rule for substitution into a power series](../../../RingTheory/formal-power-series/formal-differential-equations-and-cole-hopf-series/pderiv-subst.md)

## Sources

- R. P. Stanley, "Differentiably finite power series," *European J. Combin.* 1 (1980), 175–188 (Theorem 2.7), <https://doi.org/10.1016/S0195-6698(80)80051-5>.
- R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999), Theorem 6.4.10 (§6.4), <https://doi.org/10.1017/CBO9780511609589>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 7 (§7.3), <https://doi.org/10.1007/978-3-7091-0445-3>.
