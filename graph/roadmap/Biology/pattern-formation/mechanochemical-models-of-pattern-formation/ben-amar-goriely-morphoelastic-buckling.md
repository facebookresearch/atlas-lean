# Ben Amar–Goriely morphoelastic buckling instability

This node covers the growth-induced elastic instability analysis of M. Ben Amar and A. Goriely (2005). Decompose the total geometric deformation gradient $\mathbf{F}$ of a growing incompressible hyperelastic biological tissue multiplicatively as

$$
\mathbf{F} = \mathbf{A}\,\mathbf{G},
$$

where $\mathbf{G}$ is the local growth tensor and $\mathbf{A}$ is the elastic accommodation tensor (satisfying $\det \mathbf{A} = 1$) generating residual stresses when $\mathbf{G}$ is geometrically incompatible. Ben Amar and Goriely adapt the theory of incremental deformations to include growth and apply it to a thick spherical shell of incompressible neo-Hookean material, with strain-energy density $W(\mathbf{A}) = \frac{\mu}{2}\bigl(\operatorname{tr}(\mathbf{A}^{\mathsf{T}}\mathbf{A}) - 3\bigr)$ and shear modulus $\mu > 0$, growing anisotropically (with distinct radial and circumferential growth factors) under an external pressure. Linearizing the equilibrium equations $\operatorname{Div}\,\mathbf{P} = \mathbf{0}$ about the radially symmetric grown state gives an incremental boundary-value problem for non-radial perturbations with angular mode number $n$. Combining numerical and analytical methods, they compute from this linear problem the critical growth and pressure values at which such a mode first appears, as functions of the shell's aspect ratio and growth anisotropy, and show that large anisotropic growth alone, through the residual stress it induces, can make the shell unstable with no external load. In the simplest planar case, a laterally constrained incompressible neo-Hookean half-space grown laterally by the factor $\gamma$, the incremental problem has a surface mode exactly when $\gamma^6 - 3\gamma^4 - \gamma^2 - 1 = 0$, that is, at $\gamma_c \approx 1.839$; this is Biot's (1963) surface-instability condition $\xi^3 + \xi^2 + 3\xi - 1 = 0$ for the stretch ratio $\xi = \gamma^{-2}$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multiplicative decomposition $\mathbf{F} = \mathbf{A}\mathbf{G}$ of finite volumetric tissue growth, incompressible neo-Hookean strain-energy density, and residual stress in radially symmetric growing shells.
2. Exact derivation of the incremental equilibrium PDEs for small perturbations superimposed on a residually stressed growing finite deformation.
3. Incremental stability analysis of a growing spherical shell under external pressure, computing the critical growth threshold and the first unstable mode number $n$ as functions of shell aspect ratio and growth anisotropy.

## Sources

- M. Ben Amar and A. Goriely, "Growth and instability in elastic tissues", *Journal of the Mechanics and Physics of Solids* 53 (2005), 2284–2319.
- M. A. Biot, "Surface instability of rubber in compression", *Applied Scientific Research A* 12 (1963), 168–182.
- A. Goriely, *The Mathematics and Mechanics of Biological Growth*, Interdisciplinary Applied Mathematics, Vol. 45, Springer, New York, 2017.
