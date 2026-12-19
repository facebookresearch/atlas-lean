# Disclination screening of Gaussian curvature in curved elastic crystals

In a two-dimensional isotropic crystal embedded on a rigid curved surface $\Sigma$ of Gaussian curvature $K$, discrete topological disclinations of angular charge $s_i$ act as point sources canceling $K$ in the covariant Airy biharmonic equation and lowering elastic frustration energy.

**Theorem (Bowick–Nelson–Travesset; Bowick–Giomi).** Let $(\Sigma, g)$ be a closed oriented Riemannian $2$-manifold with Gaussian curvature $K \colon \Sigma \to \mathbb{R}$, surface area element $dA$, and Laplace–Beltrami operator $\Delta_\Sigma$. Consider an isotropic crystalline monolayer on $\Sigma$ with two-dimensional Young's modulus $Y > 0$ containing $N$ isolated disclinations at points $\mathbf{x}_1, \dots, \mathbf{x}_N \in \Sigma$ of topological charges $s_i = \frac{\pi}{3} q_i$ satisfying the neutrality condition $\sum_{i=1}^N s_i = \int_\Sigma K\, dA = 2\pi \chi(\Sigma)$.

**1. (Covariant incompatible Airy equation.)** In the tension-positive covariant stress-function formulation ($\sigma^{\alpha\beta} = \epsilon^{\alpha\gamma}\epsilon^{\beta\delta} \nabla_\gamma \nabla_\delta \Phi$), the Airy potential $\Phi$ solves the distributional biharmonic equation

$$
\frac{1}{Y} \Delta_\Sigma^2 \Phi(\mathbf{x}) = \sum_{i=1}^N s_i\, \delta_\Sigma(\mathbf{x}, \mathbf{x}_i) - K(\mathbf{x}).
$$

**2. (Screened elastic energy.)** Writing the net topological-defect minus curvature source density

$$
S(\mathbf{x}) = \sum_{i=1}^N s_i\, \delta_\Sigma(\mathbf{x}, \mathbf{x}_i) - K(\mathbf{x}),
$$

which satisfies $\int_\Sigma S\, dA = 0$, and letting $G_2(\mathbf{x}, \mathbf{y})$ be the biharmonic Green's function solving $\Delta_\Sigma^2 G_2 = \delta_\Sigma - A^{-1}$, the stretching elastic energy is

$$
E_{\mathrm{el}} = \frac{Y}{2} \iint_{\Sigma \times \Sigma} S(\mathbf{x})\, G_2(\mathbf{x}, \mathbf{y})\, S(\mathbf{y})\, dA(\mathbf{x})\, dA(\mathbf{y}),
$$

showing that positive disclinations ($s_i > 0$) screen positive Gaussian curvature ($K > 0$) and negative disclinations ($s_i < 0$) screen negative Gaussian curvature ($K < 0$).

## Depends on

- [Euler topological constraint on disclination charges in curved two-dimensional crystals](euler-poincare-disclination-charge-constraint-on-curved-surfaces.md)
- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Generalized Gauss–Bonnet–Chern theorem](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/gauss-bonnet-chern-theorem.md)

## Proof depends on

- [Euler topological constraint on disclination charges in curved two-dimensional crystals](euler-poincare-disclination-charge-constraint-on-curved-surfaces.md)
- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Generalized Gauss–Bonnet–Chern theorem](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/gauss-bonnet-chern-theorem.md)

## Sources

- M. J. Bowick, D. R. Nelson, and A. Travesset, "Interacting topological defects on frozen topographies", *Physical Review B* 62 (2000), 8738–8751, Section II (arXiv:cond-mat/9911379v1, Section 2.1, Eqs. (11)–(14)), [doi:10.1103/PhysRevB.62.8738](https://doi.org/10.1103/PhysRevB.62.8738).
- M. J. Bowick and L. Giomi, "Two-dimensional matter: order, curvature and defects", *Advances in Physics* 58 (2009), 449–563, Sections 2.3–2.4, Eqs. (45)–(48) and (55), [doi:10.1080/00018730903043166](https://doi.org/10.1080/00018730903043166).
