# Helmholtz–Smoluchowski and Henry Electrophoretic Mobility

A weakly charged rigid sphere in an electrolyte moves under a uniform field with mobility $(2\varepsilon\zeta/3\eta)f(\kappa a)$, where Henry's function $f$ increases strictly from the Hückel value $1$ for thick double layers to the Smoluchowski value $3/2$ for thin ones.

Let a rigid, nonconducting sphere of radius $a>0$ with uniform surface potential $\zeta$ be suspended in an unbounded symmetric electrolyte of permittivity $\varepsilon>0$, viscosity $\eta>0$ and inverse Debye length $\kappa>0$, under a uniform applied field $E_\infty$. Assume the Debye–Hückel regime $|e\zeta|\ll k_BT$, so the equilibrium double-layer potential is

$$
\psi(r)=\zeta\,\frac{a}{r}\,e^{-\kappa(r-a)}\qquad(r\ge a),
$$

and assume that the applied field does not distort the double layer (no relaxation), that the fluid obeys the Stokes equations with the electric body force, no-slip on the sphere, and that the particle is force free. Then the particle velocity is $U=\mu_EE_\infty$ with electrophoretic mobility

$$
\mu_E=\frac{\varepsilon}{\eta}\left[\zeta-5a^5\int_a^\infty\frac{\psi(r)}{r^6}\,dr+2a^3\int_a^\infty\frac{\psi(r)}{r^4}\,dr\right]=\frac{2\varepsilon\zeta}{3\eta}\,f(\kappa a),
$$

where, with $x=\kappa a$,

$$
f(x)=\frac32\left[1-5\int_1^\infty t^{-7}e^{-x(t-1)}\,dt+2\int_1^\infty t^{-5}e^{-x(t-1)}\,dt\right].
$$

The function $f$ is continuous on $[0,\infty)$, strictly increasing on $(0,\infty)$, satisfies $f(x)=1+x^2/16+o(x^2)$ as $x\to0$ and $f(x)\to3/2$ as $x\to\infty$. Consequently $\mu_E\to2\varepsilon\zeta/(3\eta)$ (Hückel) as $\kappa a\to0$ and $\mu_E\to\varepsilon\zeta/\eta$ (Helmholtz–Smoluchowski) as $\kappa a\to\infty$, the latter equal to the electro-osmotic slip velocity per unit field. Ohshima's formula $1+\tfrac12[1+2.5/(x(1+2e^{-x}))]^{-3}$ approximates $f(x)$ to within about one percent.

## Context

Henry's function converts measured electrophoretic mobilities into zeta potentials across the full range of particle sizes and ionic strengths and is the standard bridge between the Hückel and Smoluchowski limits in colloid science.

## Depends on

None.

## Proof depends on

None.

## Expansion

Because the applied field is weak and the double layer is undistorted, the charge density $-\varepsilon\kappa^2\psi$ is fixed and the perturbation potential solves Laplace's equation with a nonconducting-sphere boundary condition; the Stokes equations with the resulting body force are solved by the Stokes stream-function method in spherical coordinates, and the force-free condition gives the integral formula. Substituting $\psi$ and $r=at$ gives $f$; expanding the integrals in $x$ gives $f(0)=1$ and the $x^2/16$ term, and dominated convergence gives the limit $3/2$. Monotonicity: $f'(x)=\tfrac32\int_1^\infty h(t)e^{-x(t-1)}dt$ with $h(t)=(t-1)(5t^{-7}-2t^{-5})$, which is positive for $1<t<t_0=\sqrt{5/2}$, negative for $t>t_0$ and has $\int_1^\infty h=0$, so comparing $e^{-x(t-1)}$ with $e^{-x(t_0-1)}$ shows $f'(x)>0$ for $x>0$. Prerequisites are the exterior Stokes problem with body force, the force-free condition via the far-field Stokeslet, and the linearized Poisson–Boltzmann solution.

## Sources

- [D. C. Henry, The cataphoresis of suspended particles. Part I.—The equation of cataphoresis, Proc. R. Soc. Lond. A 133 (1931) 106–129](https://doi.org/10.1098/rspa.1931.0133)
- [H. Ohshima, A simple expression for Henry's function for the retardation effect in electrophoresis of spherical colloidal particles, J. Colloid Interface Sci. 168 (1994) 269–271](https://doi.org/10.1006/jcis.1994.1419)
