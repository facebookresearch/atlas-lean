# Thickness buckling threshold of an incompatible non-Euclidean disk

An unconstrained circular non-Euclidean disk of radius $R > 0$ with constant nonzero target Gaussian curvature $K_0 \neq 0$ remains flat under residual stress above a critical thickness $h_c \propto \sqrt{|K_0|}\, R^2$, and buckles out of plane into a dome ($K_0 > 0$) or saddle ($K_0 < 0$) below $h_c$.

**Theorem.** Consider an unconstrained circular isotropic plate $\omega = B_R(0) \subset \mathbb{R}^2$ ($R > 0$) of thickness $h > 0$, Young's modulus $Y > 0$, and Poisson's ratio $\nu \in (-1, 1/2)$, with radially symmetric target metric of small constant Gaussian curvature $K_{\bar a} \equiv K_0 \neq 0$ ($|K_0| R^2 \ll 1$) and vanishing target curvature tensor $\bar b = 0$, governed by the free-boundary incompatible Föppl–von Kármán energy.

**1. (Radially symmetric flat pre-stressed branch.)** There exists an explicit radially symmetric planar equilibrium ($w \equiv 0$) with biharmonic Airy potential

$$
\Phi_0(r) = \frac{Y K_0}{64}(r^2 - R^2)^2,
$$

satisfying free-edge radial traction $\sigma_{rr}(R) = 0$ and having elastic energy $E_{\mathrm{flat}} = \frac{\pi}{384} Y h K_0^2 R^6$.

**2. (Critical thickness bifurcation.)** Rescaling the linearized buckling equation $D \Delta^2 w = h[\Phi_0, w]$ around $(w = 0, \Phi_0)$ in $\xi = r / R$ produces the dimensionless eigenparameter $\lambda = 12(1 - \nu^2) |K_0| R^4 / h^2$. There exists a critical eigenvalue $\lambda_c(\nu) > 0$ (distinct for $K_0 > 0$ axisymmetric dome buckling and $K_0 < 0$ azimuthal $m = 2$ saddle buckling) such that the second variation of the incompatible Föppl–von Kármán energy is strictly positive for

$$
h > h_c = R^2 \sqrt{\frac{12(1 - \nu^2)|K_0|}{\lambda_c(\nu)}}
$$

and acquires a negative direction for $0 < h < h_c$, driving out-of-plane buckling.

## Depends on

- [Incompatible Föppl–von Kármán equations with target Gaussian curvature](incompatible-foppl-von-karman-equations.md)
- [Thin-limit energy scaling dichotomy for non-Euclidean plates](thin-limit-bending-scaling-and-isometric-immersion.md)

## Proof depends on

- [Incompatible Föppl–von Kármán equations with target Gaussian curvature](incompatible-foppl-von-karman-equations.md)
- [Thin-limit energy scaling dichotomy for non-Euclidean plates](thin-limit-bending-scaling-and-isometric-immersion.md)
- [Non-Euclidean Koiter stretching-and-bending plate functional](non-euclidean-plate-stretching-bending-functional.md)

## Expansion

Expand this bifurcation theorem into explicit spectral and variational sub-results:

1. **Flat pre-stressed Airy solution:** Verify directly that $\Phi_0(r) = \frac{Y K_0}{64}(r^2 - R^2)^2$ solves $\frac{1}{Y}\Delta^2 \Phi_0 = K_0$ with zero radial edge traction $\sigma_{rr}(R) = \frac{1}{r}\Phi_0'(R) = 0$, rim hoop stress $\sigma_{\theta\theta}(R) = \frac{1}{8} Y K_0 R^2$, center equibiaxial stress $\sigma_{rr}(0) = \sigma_{\theta\theta}(0) = -\frac{1}{16} Y K_0 R^2$, and total stretching energy $\frac{\pi}{384} Y h K_0^2 R^6$.
2. **Second variation and Rayleigh quotient:** Compute the second variation of the incompatible Föppl–von Kármán functional at $(w = 0, \Phi_0)$ and isolate the dimensionless control parameter $\lambda = 12(1 - \nu^2) |K_0| R^4 / h^2$.
3. **Mode selection for $K_0 > 0$ versus $K_0 < 0$:** Show that for $K_0 > 0$ the rim hoop stress is tensile ($\sigma_{\theta\theta}(R) > 0$) while the interior is in equibiaxial compression ($\sigma_{rr}(0) = \sigma_{\theta\theta}(0) < 0$), favoring axisymmetric dome buckling ($m = 0$), whereas for $K_0 < 0$ the rim hoop stress is compressive ($\sigma_{\theta\theta}(R) < 0$), favoring azimuthal $m = 2$ saddle buckling, and determine the lowest eigenvalue $\lambda_c(\nu)$.

## Sources

- E. Efrati, E. Sharon, and R. Kupferman, "Buckling transition and boundary layer in non-Euclidean plates", *Physical Review E* 80 (2009), 016602, Section III, [doi:10.1103/PhysRevE.80.016602](https://doi.org/10.1103/PhysRevE.80.016602).
- J. Gemmer and S. C. Venkataramani, "Shape selection in non-Euclidean plates", *Physica D: Nonlinear Phenomena* 240 (2011), 1536–1552, Section 3, [doi:10.1016/j.physd.2011.06.017](https://doi.org/10.1016/j.physd.2011.06.017).
