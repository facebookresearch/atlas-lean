# Generalized Bochner–Weitzenböck identity for Dirac bundles

The square of the Dirac operator on any Dirac bundle equals the connection Laplacian $(\nabla^S)^* \nabla^S$ plus a zero-order curvature endomorphism built from Clifford multiplication and the curvature $R^S$ of $\nabla^S$.

Let $(M, g)$ be an $n$-dimensional Riemannian manifold ($n \ge 1$) and $(S, c, \langle\cdot,\cdot\rangle_S, \nabla^S)$ a Dirac bundle with Dirac operator $D$. Define the **connection (rough) Laplacian** $(\nabla^S)^* \nabla^S : \Gamma^\infty(M, S) \to \Gamma^\infty(M, S)$ in any local orthonormal frame $\{e_1, \dots, e_n\}$ by

$$
(\nabla^S)^* \nabla^S \psi = -\sum_{j=1}^n \bigl(\nabla^S_{e_j} \nabla^S_{e_j} \psi - \nabla^S_{\nabla_{e_j} e_j} \psi\bigr),
$$

which is independent of the frame and satisfies $\int_M \langle (\nabla^S)^* \nabla^S \psi, \phi \rangle_S\, d\mathrm{vol}_g = \int_M \langle \nabla^S \psi, \nabla^S \phi \rangle\, d\mathrm{vol}_g$ for compactly supported sections.

**Theorem (Generalized Bochner–Weitzenböck identity).** On $\Gamma^\infty(M, S)$,

$$
D^2 = (\nabla^S)^* \nabla^S + \mathcal{R}^S,
$$

where the zero-order symmetric endomorphism $\mathcal{R}^S \in \Gamma^\infty(M, \operatorname{End}(S))$ is given in any local orthonormal frame $\{e_1, \dots, e_n\}$ by

$$
\mathcal{R}^S(\psi) = \frac{1}{2}\sum_{i, j = 1}^n e_i \cdot e_j \cdot R^S(e_i, e_j)\,\psi,
$$

with $R^S(X, Y) = [\nabla^S_X, \nabla^S_Y] - \nabla^S_{[X, Y]}$ denoting the curvature endomorphism of $\nabla^S$.

## Depends on

- [Atiyah–Singer spin Dirac operator and twisted Dirac operators](atiyah-singer-dirac-operator.md)
- [Curvature two-form and Bianchi identity of a bundle connection](../../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/curvature-two-form-and-bianchi-identity.md)

## Proof depends on

- [Atiyah–Singer spin Dirac operator and twisted Dirac operators](atiyah-singer-dirac-operator.md)
- [Curvature two-form and Bianchi identity of a bundle connection](../../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/curvature-two-form-and-bianchi-identity.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. II (pp. 77–165).
- N. Berline, E. Getzler, and M. Vergne, [*Heat Kernels and Dirac Operators*](https://doi.org/10.1007/978-3-642-58088-8), Springer, 1992, Ch. 3, §3.5 (p. 122).
