# Modified SQG vortex-patch contour dynamics and finite-time blow-up

For $\alpha$-SQG patch solutions $\theta = \mathbf{1}_{D(t)}$, the patch boundary evolves by a singular contour-dynamics PDE admitting local-in-time $H^3$ solutions for $\alpha \in (0, 1/2]$ (unique on $(0, 1/2)$) and finite-time boundary singularities on the half-plane for $\alpha \in (0, 1/24)$.

**Theorem (Gancedo; Kiselev–Ryzhik–Yao–Zlatoš).** Consider the $\alpha$-SQG equation $\partial_t \theta + (u \cdot \nabla)\theta = 0$ with $u = \nabla^\perp (-\Delta)^{-1 + \alpha} \theta$ and $\alpha \in (0, 1/2]$ (where $\alpha = 0$ is 2D Euler and $\alpha = 1/2$ is SQG) for vortex-patch weak solutions $\theta(x, t) = \sum_{j=1}^m c_j \mathbf{1}_{D_j(t)}(x)$.

1. **Contour-dynamics local existence (Gancedo 2008):** On $\mathbb{R}^2$, parameterizing a simple closed $H^3$ patch boundary $\partial D(t) = \{z(\gamma, t) : \gamma \in \mathbb{T}\}$ yields the singular contour-dynamics equation

$$
\partial_t z(\gamma, t) = c_\alpha \int_{\mathbb{T}} \frac{\partial_\gamma z(\gamma, t) - \partial_\gamma z(\gamma', t)}{|z(\gamma, t) - z(\gamma', t)|^{2\alpha}} \, d\gamma'
$$

(up to tangential reparameterization), which admits local-in-time $H^3$ simple closed contour solutions for every $\alpha \in (0, 1/2]$ (with uniqueness of the contour equation proved for $\alpha \in (0, 1/2)$).
2. **Half-plane finite-time singularity (Kiselev–Ryzhik–Yao–Zlatoš 2016, Theorem 1.3):** On the upper half-plane $\mathbb{R}_+^2 = \mathbb{R} \times (0, \infty)$ with the Dirichlet fractional Laplacian, for every $\alpha \in (0, 1/24)$, there exist odd-symmetric initial data $\theta_0 = \mathbf{1}_{D_1(0)} - \mathbf{1}_{D_2(0)}$ consisting of two $H^3$ patches touching the boundary $\partial\mathbb{R}_+^2$ whose unique local $H^3$ patch solution forms a finite-time singularity (two patches touch, a patch boundary touches itself, or a patch boundary loses $H^3$ regularity) at a finite time $T_* < \infty$, in contrast to global regularity of 2D Euler patches ($\alpha = 0$) on $\mathbb{R}_+^2$.

## Depends on

- [Surface quasi-geostrophic and alpha-SQG active scalar equations](surface-quasi-geostrophic-active-scalar-equation.md)

## Proof depends on

- [Surface quasi-geostrophic and alpha-SQG active scalar equations](surface-quasi-geostrophic-active-scalar-equation.md)
- [Nonintegrability by local comparison with the reciprocal](../../../../MeasureTheory/integration/bochner-integration-and-integrability/nonintegrability-of-the-reciprocal-on-a-ray/nonintegrability-by-local-reciprocal-comparison.md)

## Expansion

A complete expansion splits this node into: (1) Green–Stokes derivation of the $\alpha$-SQG contour-dynamics equation and cancellation of the non-integrable kernel singularity at $\alpha = 1/2$ via tangential subtraction; (2) $H^3$ energy estimates for the contour PDE (Gancedo 2008); (3) half-plane Dirichlet Biot–Savart kernel asymptotics and the Kiselev–Ryzhik–Yao–Zlatoš hyperbolic boundary flow barrier; and (4) finite-time breakdown estimate forcing $T_* < \infty$ for $\alpha \in (0, 1/24)$.

## Sources

- F. Gancedo, *Existence for the $\alpha$-patch model and the QG sharp front in Sobolev spaces*, Adv. Math. 217(6) (2008), 2569–2598, Sections 3–4, [DOI:10.1016/j.aim.2007.10.010](https://doi.org/10.1016/j.aim.2007.10.010).
- A. Kiselev, L. Ryzhik, Y. Yao, and A. Zlatoš, *Finite time singularity for the modified SQG patch equation*, Ann. of Math. (2) 184(3) (2016), 909–948, Theorems 1.1 and 1.3, [DOI:10.4007/annals.2016.184.3.7](https://doi.org/10.4007/annals.2016.184.3.7).
