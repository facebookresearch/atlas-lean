# Noether's first theorem for field theories

Every infinitesimal divergence symmetry of a first-order Lagrangian density on $J^1 E$ determines a differential $(m-1)$-form current that is closed along every $C^2$ solution of the Euler–Lagrange equations.

Let $\pi : E \to M$ be a smooth fibered manifold over an oriented $m$-manifold $M$ ($m \ge 1$), and let $\mathcal{L} = L\,\mathrm{vol}$ be a smooth first-order Lagrangian density on $J^1 E$ with Poincaré–Cartan form $\Theta_{\mathcal{L}}$.

A projectable smooth vector field $X = \xi^\mu(x)\partial_{x^\mu} + \varphi^a(x, u)\partial_{u^a}$ on $E$ is an infinitesimal divergence symmetry of $\mathcal{L}$ if there exists a smooth horizontal $(m-1)$-form $\alpha = B^\mu(x, u)\,\mathrm{vol}_\mu$ on $E$ (or on $J^1 E$) such that for every smooth local section $\phi$,

$$
(j^1 \phi)^*\!\left( \mathcal{L}_{\operatorname{pr}^{(1)} X} \mathcal{L} \right) = d\!\left( (j^1 \phi)^* \alpha \right).
$$

**Theorem (Noether's first theorem).** Let $X$ be an infinitesimal divergence symmetry of $\mathcal{L}$ with boundary $(m-1)$-form $\alpha$. Define the Noether $(m-1)$-form current on $J^1 E$ by

$$
\mathcal{J}_{X, \alpha} = \iota_{\operatorname{pr}^{(1)} X} \Theta_{\mathcal{L}} - \alpha.
$$

Then for every $C^2$ section $\phi : U \to E$ satisfying the Euler–Lagrange equations $\mathcal{E}_a(L)(j^2 \phi) = 0$, the pullback $(m-1)$-form $J(\phi) = (j^1 \phi)^* \mathcal{J}_{X, \alpha}$ is closed on $U$:

$$
d\!\left( (j^1 \phi)^* \mathcal{J}_{X, \alpha} \right) = 0.
$$

In oriented adapted coordinates, writing $(j^1 \phi)^* \mathcal{J}_{X, \alpha} = J^\mu \,\mathrm{vol}_\mu$, the components are

$$
J^\mu = \frac{\partial L}{\partial u^a_\mu}(\varphi^a - u^a_\nu \xi^\nu) + L\,\xi^\mu - B^\mu
$$

and satisfy the continuity equation $\frac{d J^\mu}{dx^\mu} = 0$ on shell. For $m = 1$ with $\xi = 0$, this specializes to the conserved mechanical Noether charge. By Stokes's theorem, for a compactly supported spatial slice $\Sigma$ with $\partial\Sigma = \emptyset$, the integrated charge $Q_\Sigma(\phi) = \int_\Sigma (j^1 \phi)^* \mathcal{J}_{X, \alpha}$ is independent of homologous deformations of $\Sigma$.

## Depends on

- [First variation and Euler–Lagrange equations on jet bundles](lagrangian-density-and-euler-lagrange-field-equations.md)
- [Poincaré–Cartan form and first-variation formula](poincare-cartan-form-and-multisymplectic-variation.md)

## Proof depends on

- [First variation and Euler–Lagrange equations on jet bundles](lagrangian-density-and-euler-lagrange-field-equations.md)
- [Poincaré–Cartan form and first-variation formula](poincare-cartan-form-and-multisymplectic-variation.md)

## Sources

- P. J. Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed., Graduate Texts in Mathematics 107, Springer, 1993. https://doi.org/10.1007/978-1-4612-4350-2, Chapter 5, §5.3, Theorem 5.58 (Noether's theorem for divergence symmetries).
- Y. Kosmann-Schwarzbach, *The Noether Theorems: Invariance and Conservation Laws in the Twentieth Century*, Springer, 2011. https://doi.org/10.1007/978-0-387-87868-3, Chapter 1 and Chapter 4 (Noether's 1918 first theorem in geometric and variational form).
