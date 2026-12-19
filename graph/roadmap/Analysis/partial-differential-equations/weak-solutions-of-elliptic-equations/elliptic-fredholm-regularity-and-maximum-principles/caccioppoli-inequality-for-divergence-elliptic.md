# Caccioppoli energy inequality for divergence-form elliptic equations

For a weak solution of a divergence-form elliptic equation with bounded measurable coefficients, the local $L^2$ gradient norm on an inner ball is bounded by the $L^2$ oscillation on a concentric outer ball divided by the radial gap.

Let $U \subseteq \mathbb{R}^n$ be open, let $A = (a^{ij}) \in L^\infty(U; \mathbb{R}^{n \times n})$ satisfy the uniform ellipticity and boundedness bounds

$$
\lambda |\xi|^2 \le \sum_{i,j=1}^n a^{ij}(x) \xi_i \xi_j \quad \text{and} \quad |a^{ij}(x)| \le \Lambda
$$

for almost every $x \in U$, all $\xi \in \mathbb{R}^n$, and constants $0 < \lambda \le \Lambda$. If $u \in H^1(U)$ is a weak solution of $-\operatorname{div}(A \nabla u) = 0$ in $U$, then for every pair of concentric balls $B_r(x_0) \subset B_R(x_0) \subset\subset U$ with $0 < r < R$ and every constant $k \in \mathbb{R}$,

$$
\int_{B_r(x_0)} |\nabla u|^2\,dx \le \frac{C}{(R - r)^2} \int_{B_R(x_0)} |u - k|^2\,dx,
$$

where $C = C(n, \lambda, \Lambda) > 0$ depends only on $n$ and the ellipticity ratio $\Lambda / \lambda$. The proof tests the weak formulation with $v = \zeta^2 (u - k)$ for a smooth cutoff $\zeta \in C_c^\infty(B_R(x_0))$ with $\zeta \equiv 1$ on $B_r(x_0)$ and $|\nabla \zeta| \le 2/(R - r)$, then absorbs $|\nabla u|$ via Young's inequality.

## Expansion

Statement prerequisites:

- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)
- [Sobolev space $H^1(U)$](../mem-h1-on.md)
- [Test function on an open set](../is-test-function-on.md)

Proof prerequisites:

- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)
- [Sobolev space $H^1(U)$](../mem-h1-on.md)
- [Test function on an open set](../is-test-function-on.md)

## Sources

- [J. Moser, On Harnack's theorem for elliptic differential equations, *Comm. Pure Appl. Math.* 14 (1961), 577–591](https://doi.org/10.1002/cpa.3160140329), Section 2, pp. 579–581.
- [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001](https://doi.org/10.1007/978-3-642-61798-0), Section 8.6, proof of Theorem 8.17, pp. 194–196.
