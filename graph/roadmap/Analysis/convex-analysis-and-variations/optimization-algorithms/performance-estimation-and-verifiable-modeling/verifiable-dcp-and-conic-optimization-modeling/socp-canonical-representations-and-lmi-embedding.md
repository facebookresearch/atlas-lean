# SOCP canonical representations and Schur-complement LMI embedding

Every second-order cone constraint $(x, t) \in \mathcal{Q}^{n+1}$ embeds identically into a linear matrix inequality $\begin{pmatrix} t I_n & x \\ x^\top & t \end{pmatrix} \succeq 0$, while convex quadratic, hyperbolic, geometric-mean, and rational $\ell_p$-norm constraints admit exact finite-size SOCP graph implementations.

Let $n \ge 1$.

**Exact LMI embedding of the Lorentz cone:** For every $(x, t) \in \mathbb{R}^n \times \mathbb{R}$,

$$
\|x\|_2 \le t \quad \Longleftrightarrow \quad \begin{pmatrix} t I_n & x \\ x^\top & t \end{pmatrix} \succeq 0.
$$

Proof: if $t > 0$, by the Schur complement criterion the block matrix is positive semidefinite iff $t - x^\top (t I_n)^{-1} x = t - \|x\|_2^2 / t \ge 0 \iff \|x\|_2 \le t$; if $t = 0$, positive semidefiniteness forces $x = 0$ (as every $2 \times 2$ principal minor $-x_i^2 \ge 0$ vanishes); if $t < 0$, the diagonal entries are negative, so both sides fail.

**Exact SOCP graph implementations of key convex atoms:**

- **Convex quadratic constraint:** $\|A x + b\|_2^2 \le c^\top x + d$ iff $\bigl(A x + b,\, \frac{1}{2},\, c^\top x + d\bigr) \in \mathcal{Q}_r^{m+2}$ (with $c^\top x + d \ge 0$).
- **Hyperbolic / quadratic-over-linear constraint:** For $y > 0$, $\|x\|_2^2 / y \le z \iff (x, y/2, z) \in \mathcal{Q}_r^{n+2}$.
- **Geometric mean ($k = 2^m$):** $(x_1 \cdots x_{2^m})^{1/2^m} \ge t$ for $x_i \ge 0, t \ge 0$ reduces via a binary tree of $2^m - 1$ three-dimensional rotated cones $u^2 \le v w$ ($v, w \ge 0$).
- **Rational $\ell_p$ norms ($p = r/s \ge 1$, $r, s \in \mathbb{Z}_{>0}$):** The epigraph $\|x\|_p \le t$ ($t > 0$) reduces to $\sum_{i=1}^n u_i \le t$ with $|x_i|^{r/s} \le u_i t^{(r-s)/s}$, equivalently $|x_i| \le u_i^{s/r} t^{(r-s)/r}$, which encodes into $O(n \log r)$ three-dimensional rotated second-order cones via the binary geometric-mean tower.

Consequently, every LP embeds into SOCP, and every SOCP embeds into SDP with explicit polynomial dimension overhead.

## Depends on

- [Second-order cone, rotated Lorentz cone, and self-duality](second-order-cone-and-self-duality.md)
- [Conic graph implementations of convex and concave atoms](conic-graph-implementation-of-convex-atoms.md)
- [The Schur complement of a positive definite block matrix is positive semidefinite](../../../../../LinearAlgebra/positive-definite-matrices/positive-definiteness-of-schur-complements/schur-complement-pos-semidef.md)

## Proof depends on

- [Second-order cone, rotated Lorentz cone, and self-duality](second-order-cone-and-self-duality.md)
- [Positive definiteness of a block matrix via the Schur complement](../../../../../LinearAlgebra/positive-definite-matrices/sylvester-s-criterion/from-blocks.md)

## Sources

- A. Ben-Tal and A. Nemirovski, *Lectures on Modern Convex Optimization*, SIAM, 2001, Section 3.3, [doi:10.1137/1.9780898718829](https://doi.org/10.1137/1.9780898718829).
- F. Alizadeh and D. Goldfarb, "Second-order cone programming," *Mathematical Programming* 95(1):3–51, 2003, Section 2.1, [doi:10.1007/s10107-002-0339-5](https://doi.org/10.1007/s10107-002-0339-5).
