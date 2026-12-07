# Linear stability of the Schwarzschild exterior to gravitational perturbations

Solutions of the linearized vacuum Einstein equations around a Schwarzschild black hole remain uniformly bounded and decay inverse-polynomially to a linearized Kerr solution, after modding out pure gauge perturbations.

Consider the vacuum Einstein equations $\operatorname{Ric}(g) = 0$ linearized around the Schwarzschild exterior spacetime $(M_{\mathrm{ext}}, g_M)$ of mass $M > 0$, formulated in double-null gauge (in terms of linearized metric, Ricci-coefficient, and null-curvature quantities). Two distinguished classes of non-decaying linear solutions exist: (a) pure linearized diffeomorphisms (gauge modes), and (b) the four-parameter family of linearized Kerr perturbations (mass shift $\delta M$ and three angular-momentum parameters $\delta a_i$, supported in spherical harmonics $\ell = 0, 1$).

**Theorem (Dafermos–Holzegel–Rodnianski 2019).** Every smooth solution to the linearized vacuum Einstein equations on the Schwarzschild exterior arising from regular asymptotically flat initial data on a horizon-penetrating spacelike slice $\Sigma_0$ satisfies:

1. **Teukolsky–Regge–Wheeler decoupling:** The gauge-invariant extreme null Weyl curvature components $\alpha$ and $\underline{\alpha}$ (spin $\pm 2$) satisfy decoupled Teukolsky equations, which transform via explicit differential Chandrasekhar operators into the tensorial Regge–Wheeler equation for symmetric traceless $S^2_{u, v}$ $2$-tensors $\Psi$ (with $\Omega^2 = 1 - \frac{2M}{r}$):

$$
\Omega \not\!\nabla_3(\Omega \not\!\nabla_4 \Psi) - \Omega^2 \not\!\Delta \Psi + \Omega^2 \left(\frac{4}{r^2} - \frac{6M}{r^3}\right) \Psi = 0.
$$

2. **Boundedness and decay:** After subtracting an explicit linearized Kerr solution (determined uniquely from the initial data) and passing to an initial-data-normalized double-null gauge, every linearized metric, connection, and curvature component remains uniformly bounded up to $\mathcal{H}^+$ and decays inverse-polynomially in time.

## Depends on

- [Schwarzschild metric](../../physical-cosmology/black-holes/schwarzschild-metric.md)
- [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)
- [Einstein field equation with matter and cosmological constant](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)

## Proof depends on

- [Schwarzschild metric](../../physical-cosmology/black-holes/schwarzschild-metric.md)
- [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)

## Expansion

Break this frontier theorem into: (1) linearized double-null structure and Bianchi equations around Schwarzschild and identification of pure gauge and $\ell = 0, 1$ linearized Kerr modes; (2) derivation of the spin-$\pm 2$ Teukolsky equations for $\alpha, \underline{\alpha}$ and the physical-space Chandrasekhar transformation to the Regge–Wheeler equation; (3) boundedness, Morawetz, and $r^p$ decay estimates for Regge–Wheeler and transport back to $\alpha, \underline{\alpha}$; and (4) elliptic Hodge estimates on spheres and initial-data/horizon-normalized gauge fixing recovering decay of all linearized Ricci coefficients and metric perturbations.

## Sources

- M. Dafermos, G. Holzegel and I. Rodnianski, "The linear stability of the Schwarzschild solution to gravitational perturbations", *Acta Mathematica* 222 (2019), 1–214. https://doi.org/10.4310/ACTA.2019.v222.n1.a1, Theorem 1 and §§1–14 (complete proof of linear gravitational stability of Schwarzschild).
