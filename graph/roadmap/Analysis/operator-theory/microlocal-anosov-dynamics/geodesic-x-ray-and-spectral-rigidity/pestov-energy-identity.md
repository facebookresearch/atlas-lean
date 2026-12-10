# Pestov energy identity on unit tangent bundles

For any smooth function $u$ on the unit tangent bundle $SM$ of a compact Riemannian $n$-manifold $(M, g)$ (vanishing on $\partial SM$ when $\partial M \neq \emptyset$), the Pestov energy identity expresses $\|\overset{v}{\nabla}(X u)\|_{L^2}^2$ in terms of $\|X(\overset{v}{\nabla} u)\|_{L^2}^2$, the curvature form $-(R \overset{v}{\nabla} u, \overset{v}{\nabla} u)_{L^2}$, and $(n - 1)\|X u\|_{L^2}^2$.

Let $(M, g)$ be a compact smooth Riemannian manifold of dimension $n \ge 2$ (either closed without boundary, or compact with smooth boundary $\partial M$), and let $u \in C^\infty(SM; \mathbb{R})$ satisfy $u|_{\partial SM} = 0$ whenever $\partial M \neq \emptyset$. Define the curvature quadratic form on sections $Z \in C^\infty(SM; \mathcal{Z})$ by

$$
(R Z, Z)_{L^2(SM)} := \int_{SM} g_x\bigl(R_x(Z(x, v), v) v,\, Z(x, v)\bigr)\,d\Sigma(x, v),
$$

which satisfies $(R Z, Z)_{L^2(SM)} \le 0$ whenever $(M, g)$ has nonpositive sectional curvature $K \le 0$.

**Theorem (Integrated Pestov identity).** Every $u \in C^\infty(SM; \mathbb{R})$ (with $u|_{\partial SM} = 0$ if $\partial M \neq \emptyset$) satisfies

$$
\bigl\|\overset{v}{\nabla}(X u)\bigr\|_{L^2(SM)}^2 = \bigl\|X(\overset{v}{\nabla} u)\bigr\|_{L^2(SM)}^2 - (R \overset{v}{\nabla} u, \overset{v}{\nabla} u)_{L^2(SM)} + (n - 1)\|X u\|_{L^2(SM)}^2.
$$

## Depends on

- [Vertical and horizontal gradients on the unit tangent bundle](vertical-and-horizontal-gradients-on-unit-tangent-bundle.md)

## Proof depends on

- [Vertical and horizontal gradients on the unit tangent bundle](vertical-and-horizontal-gradients-on-unit-tangent-bundle.md)
- [Contact and Reeb properties of the canonical Liouville form on $SM$](../anosov-and-contact-flows/geodesic-vector-field-is-reeb-field.md)

## Sources

- G. P. Paternain, M. Salo, and G. Uhlmann, *Invariant distributions, Beurling transforms and tensor tomography in higher dimensions*, Math. Ann. 363 (2015), no. 1–2, 305–362, Proposition 3.3, [DOI: 10.1007/s00208-015-1169-0](https://doi.org/10.1007/s00208-015-1169-0).
- G. P. Paternain, M. Salo, and G. Uhlmann, *Geometric Inverse Problems: With Emphasis on Two Dimensions*, Cambridge University Press, 2023, Proposition 14.1.7, [DOI: 10.1017/9781009039901](https://doi.org/10.1017/9781009039901).
