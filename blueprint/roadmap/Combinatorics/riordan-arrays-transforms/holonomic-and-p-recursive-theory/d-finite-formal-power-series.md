# D-finite formal power series

A formal power series $y(x) \in K[[x]]$ over a field $K$ of characteristic $0$ is D-finite (differentiably finite, or holonomic) when it satisfies a nontrivial homogeneous linear differential equation with polynomial coefficients.

Let $K$ be a field of characteristic $0$, let $K[[x]]$ be the ring of univariate formal power series over $K$ with formal derivative $D_x\bigl(\sum_{n \ge 0} a_n x^n\bigr) = \sum_{n \ge 0} (n + 1) a_{n + 1} x^n$, and let $K((x))$ be its field of formal Laurent series containing $K(x)$. A formal power series $y \in K[[x]]$ is **D-finite** (or **differentiably finite**) of order at most $r \in \mathbb{N}$ if there exist polynomials $p_0, \dots, p_r \in K[x]$ with $p_r \neq 0$ such that

$$
p_r(x)\, y^{(r)}(x) + p_{r - 1}(x)\, y^{(r - 1)}(x) + \cdots + p_0(x)\, y(x) = 0
$$

in $K[[x]]$. Equivalently, the $K(x)$-vector subspace of $K((x))$ spanned by all formal derivatives $\{y^{(m)} : m \in \mathbb{N}\}$ is finite-dimensional, and its dimension is the minimal order of a nonzero annihilating linear differential operator in $K[x]\langle D_x \rangle$.

## Remarks

The characteristic-$0$ assumption ensures that the formal derivative $D_x$ has kernel $K$ and avoids the collapse $D_x^p = 0$ in characteristic $p > 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. P. Stanley, "Differentiably finite power series," *European J. Combin.* 1 (1980), 175–188 (§1–§2), <https://doi.org/10.1016/S0195-6698(80)80051-5>.
- R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999), Chapter 6 (§6.4), <https://doi.org/10.1017/CBO9780511609589>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 7 (§7.1), <https://doi.org/10.1007/978-3-7091-0445-3>.
