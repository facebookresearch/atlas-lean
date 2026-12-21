# D-finite formal power series

Let $K$ be a field. A formal power series $y \in K[[x]]$ is **D-finite** (differentiably finite, or holonomic) if there is a nonnegative integer $r$ and there are polynomials $p_0,\ldots,p_r \in K[x]$ with $p_r \ne 0$ such that

$$
\sum_{j=0}^{r} p_j(x)\,y^{(j)}(x) = 0 \quad\text{in } K[[x]].
$$

Here $y^{(0)}=y$, and each further derivative is obtained by applying the formal derivative

$$
D_x\left(\sum_{n\ge 0} a_n x^n\right) = \sum_{n\ge 0} (n+1)a_{n+1}x^n.
$$

For a fixed $r$, the existence of such polynomials means that $y$ is **D-finite of order at most $r$**. In particular, for $r=0$ the equation is $p_0 y=0$ with $p_0\ne 0$.

Equivalently, view the derivatives of $y$ as elements of the Laurent series field $K((x))$. Then $y$ is D-finite if and only if the span of $\{y^{(m)}:m\ge 0\}$ over the rational function field $K(x)$ is finite-dimensional. In that case its dimension is the least possible $r$ in the equation above. This characterisation applies in particular in characteristic zero.

## Sources

- `MathlibExt.RingTheory.PowerSeries.DFinite`: `PowerSeries.IsDFinite` and `PowerSeries.IsDFiniteOfOrder` for the definitions, `PowerSeries.isDFinite_iff_finiteDimensional` for the equivalence and `PowerSeries.isLeast_finrank_span_iterate_derivative` for the least order.
- R. P. Stanley, “Differentiably finite power series,” *European J. Combin.* 1 (1980), 175–188, §§1–2 (not read; unverified), <https://doi.org/10.1016/S0195-6698(80)80051-5>.
- R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999), §6.4 (not read; unverified), <https://doi.org/10.1017/CBO9780511609589>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), §7.1 (not read; unverified), <https://doi.org/10.1007/978-3-7091-0445-3>.
