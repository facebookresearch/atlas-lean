# Spacetime harmonic functions and the harmonic-level-set positive mass theorem

Integrating Bochner's identity along the level sets of harmonic maps to $S^1$ and asymptotically linear spacetime harmonic functions yields direct integral lower bounds on scalar curvature and ADM energy-momentum in dimension three, proving both $T^3$ positive-scalar-curvature obstructions and $E \ge |P|$.

1. (**Stern's $S^1$-harmonic level-set inequality.**) Let $(M^3, g)$ be a closed, oriented smooth Riemannian $3$-manifold without boundary and let $u : M^3 \to S^1 = \mathbb{R}/\mathbb{Z}$ be a nonconstant smooth harmonic map ($\Delta_g u = 0$). Then for regular level sets $\Sigma_\theta = u^{-1}(\theta)$ (which occur for almost every $\theta \in S^1$ by Sard's theorem),

$$\frac{1}{2} \int_{S^1} \int_{\Sigma_\theta} \left(\frac{|\nabla^2 u|^2}{|\nabla u|^2} + R_g\right) dA\,d\theta \le \int_{S^1} 2\pi \chi(\Sigma_\theta)\,d\theta.$$

In particular, if $M^3$ is a closed oriented $3$-manifold with first Betti number $b_1(M^3) \ge 1$ containing no nonseparating embedded $2$-sphere (such as $T^3$ or any connected sum $T^3 \# X$ where $X$ contains no nonseparating $2$-sphere), then $M^3$ admits no metric of strictly positive scalar curvature.

2. (**Spacetime harmonic functions and the $3$-dimensional positive mass theorem.**) Let $(M^3, g, k)$ be a complete smooth asymptotically flat $3$-dimensional initial data set (decay order $\tau > 1/2$, $k_{ij} = O(r^{-\tau - 1})$, $(\mu, J) \in L^1(M)$) obeying the dominant energy condition $\mu \ge |J|_g$ everywhere, where $2\mu = R_g + (\operatorname{tr}_g k)^2 - |k|_g^2$ and $J = \operatorname{div}_g\bigl(k - (\operatorname{tr}_g k) g\bigr)$. Pass to an exterior region $M_{\mathrm{ext}} \subseteq M^3$ diffeomorphic to $\mathbb{R}^3$ minus finitely many open balls whose boundary $\partial M_{\mathrm{ext}}$ (possibly empty when $M^3 \cong \mathbb{R}^3$ has a single end) consists of outermost minimal or apparent-horizon spheres. For any unit vector $v \in S^2 \subset \mathbb{R}^3$, there exists an asymptotically linear **spacetime harmonic function** $u \in C^{2,\alpha}_{\mathrm{loc}}(M_{\mathrm{ext}})$ solving

$$\Delta_g u + (\operatorname{tr}_g k)\,|\nabla_g u| = 0 \quad \text{on } M_{\mathrm{ext}}, \qquad \frac{\partial u}{\partial \nu} = 0 \quad \text{on } \partial M_{\mathrm{ext}}, \qquad u(x) = \langle v, x \rangle + O(r^{1 - \tau}) \quad \text{as } r \to \infty.$$

Choosing $v$ aligned with the ADM momentum direction (so the boundary flux yields $E - |P|$) and integrating the spacetime Bochner identity over the regular level sets of $u$ on $M_{\mathrm{ext}}$ gives the explicit lower bound (Hirsch–Kazaras–Khuri 2022)

$$E - |P| \ge \frac{1}{16\pi} \int_{M_{\mathrm{ext}} \cap \{|\nabla u| > 0\}} \left(\frac{\left|\nabla^2 u + |\nabla u|\,k\right|^2}{|\nabla u|} + 2\bigl(\mu - |J|_g\bigr)|\nabla u|\right) dV_g \ge 0.$$

In the time-symmetric case $k \equiv 0$, $u$ is ordinary $g$-harmonic ($\Delta_g u = 0$) on $M_{\mathrm{ext}}$ with $\partial_\nu u = 0$ on $\partial M_{\mathrm{ext}}$ (minimal boundary), yielding the Bray–Kazaras–Khuri–Stern Riemannian mass formula $m_{\mathrm{ADM}}(g) \ge \frac{1}{16\pi} \int_{M_{\mathrm{ext}} \cap \{|\nabla u| > 0\}} \bigl(\frac{|\nabla^2 u|^2}{|\nabla u|} + R_g |\nabla u|\bigr)\,dV_g$, with equality forcing $(M_{\mathrm{ext}}, g)$ to be isometric to Euclidean $\mathbb{R}^3$.

## Depends on

- [Bochner–Weitzenböck identity](../bochner-and-hodge-theory/bochner-weitzenbock-identity.md)
- [Scalar curvature](../../curvature-of-riemannian-manifolds/scalar-curvature.md)
- [Asymptotically flat manifolds and ADM mass](../../../../Physics/relativity-and-mathematical-physics/positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md)
- [Riemannian positive mass theorem (Schoen–Yau)](../../../../Physics/relativity-and-mathematical-physics/positive-mass-and-black-hole-stability/riemannian-positive-mass-theorem.md)

## Proof depends on

- [Bochner–Weitzenböck identity](../bochner-and-hodge-theory/bochner-weitzenbock-identity.md)
- [Laplace–Beltrami operator](../laplacian.md)
- [Gauss–Bonnet–Chern theorem](../../../differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/gauss-bonnet-chern-theorem.md)
- [Asymptotically flat manifolds and ADM mass](../../../../Physics/relativity-and-mathematical-physics/positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md)

## Sources

- D. L. Stern, [*Scalar curvature and harmonic maps to $S^1$*](https://doi.org/10.4310/jdg/1669998185), J. Differential Geom. 122 (2022), 259–269, Theorem 1.1.
- H. L. Bray, D. P. Kazaras, M. A. Khuri, and D. L. Stern, [*Harmonic functions and the mass of 3-dimensional asymptotically flat Riemannian manifolds*](https://doi.org/10.1007/s12220-022-00924-0), J. Geom. Anal. 32 (2022), Article 184, Theorem 1.2.
- S. Hirsch, D. Kazaras, and M. Khuri, [*Spacetime harmonic functions and the mass of 3-dimensional asymptotically flat initial data for the Einstein equations*](https://doi.org/10.4310/jdg/1669998184), J. Differential Geom. 122 (2022), 223–258, Theorem 1.2.
