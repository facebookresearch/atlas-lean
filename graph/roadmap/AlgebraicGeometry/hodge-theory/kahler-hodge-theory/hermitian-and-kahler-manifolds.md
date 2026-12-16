# Hermitian and Kähler manifolds

A Hermitian manifold is a complex manifold equipped with a smoothly varying Hermitian inner product on its holomorphic tangent bundle, and it is Kähler when the associated real $(1,1)$-form $\omega$ is closed.

Let $X$ be a connected smooth complex manifold of complex dimension $n \ge 0$ with integrable almost complex structure $J \in \operatorname{End}(T_{\mathbb{R}} X)$ ($J^2 = -\operatorname{id}$). A **Hermitian metric** on $X$ is a smooth Riemannian metric $g$ on the underlying $2n$-dimensional real manifold such that $g(Ju, Jv) = g(u, v)$ for all $x \in X$ and $u, v \in T_{\mathbb{R}, x} X$. Equivalently, in local holomorphic coordinates $(z_1, \dots, z_n)$, $h = \sum_{j,k=1}^n h_{j\bar k}(z)\, dz_j \otimes d\bar z_k$ with $(h_{j\bar k}(z))$ positive definite Hermitian and $g = \operatorname{Re}(h)$.

The **fundamental $(1,1)$-form** (or **Kähler form**) attached to $(X, J, g)$ is the real smooth $2$-form $\omega \in \mathcal{A}^{1,1}_{\mathbb{R}}(X)$ defined by

$$\omega(u, v) = g(Ju, v) \qquad (u, v \in T_{\mathbb{R}, x} X),$$

which in local holomorphic coordinates reads

$$\omega = \frac{i}{2} \sum_{j,k=1}^n h_{j\bar k}(z)\, dz_j \wedge d\bar z_k = -\operatorname{Im}(h).$$

The triple $(X, J, g)$ is a **Kähler manifold** if $d\omega = 0$. Equivalently, at every point $x \in X$ there exist local holomorphic coordinates $(z_1, \dots, z_n)$ centered at $x$ (holomorphic geodesic coordinates) in which $h_{j\bar k}(z) = \delta_{jk} + O(|z|^2)$, or equivalently $\nabla^g J = 0$ for the Levi-Civita connection $\nabla^g$ of $g$. When $n \ge 1$ and $(X, \omega)$ is compact Kähler, $\omega^n / n!$ is the Riemannian volume form and $d\omega = 0$ implies $[\omega]^k \ne 0$ in $H^{2k}_{\mathrm{dR}}(X)$ for every $0 \le k \le n$.

## Depends on

- [Almost Complex Structure](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/almost-complex-structures-on-vector-spaces/almost-complex-structure.md)
- [Kahler Structure](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/k-hler-cones-and-numerical-positivity/kahler-class-geometry/kahler-structure.md)

## Proof depends on

- [Almost Complex Structure](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/almost-complex-structures-on-vector-spaces/almost-complex-structure.md)
- [Kahler Structure](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/k-hler-cones-and-numerical-positivity/kahler-class-geometry/kahler-structure.md)

## Sources

- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §3.1, Definition 3.12 and Proposition 3.14.
- D. Huybrechts, [*Complex Geometry: An Introduction*](https://doi.org/10.1007/b137952), Universitext, Springer, 2005, §3.1, Definition 3.1.6 and Proposition 3.1.7.
- P. Griffiths and J. Harris, [*Principles of Algebraic Geometry*](https://doi.org/10.1002/9781118032527), Wiley Classics Library, 1994, Ch. 0, §7, pp. 107–109.
