# Components of a two-phase liquid-plug formation model

This page states the components of the model: the capillary force is an input whose sign the source does not settle
(held clause below), so the stated components do not form a closed model.

A rigid circular tube of radius $a > 0$ and length $L > 0$ is coated on its inner surface by a Newtonian liquid film of
mean thickness $h$, viscosity $\mu_L > 0$ and density $\rho_L > 0$, surrounding a gas core of viscosity $\mu_G > 0$ and
density $\rho_G > 0$; the surface tension $\sigma > 0$ is constant. The page requires $0 < 1.1\,h < a$, so that the initial
interface radius below satisfies $R_I \ge a - 1.1\,h > 0$ (page restriction; the positivity conditions are likewise the
page's). In cylindrical coordinates $(r, \phi, z)$ the interface starts at

$$r = R_I(z) = a - h\,\bigl[1 - 0.1 \cos(2\pi z / L)\bigr].$$

With lengths scaled by $a$, time by $\mu_L a/\sigma$, pressure by $\sigma/a$ and velocity by $\sigma/\mu_L$, the flow
satisfies the single-field equations

$$\partial_t \tilde\varrho + \mathbf u \cdot \nabla \tilde\varrho = 0, \qquad \nabla \cdot \mathbf u = 0, \qquad La\, \tilde\varrho\,(\partial_t \mathbf u + \mathbf u \cdot \nabla \mathbf u) = -\nabla p + \nabla \cdot \bigl[\tilde\mu\,(\nabla \mathbf u + \nabla^T \mathbf u)\bigr] + \mathbf f_s ,$$

where $\mathbf u = (u_r, u_\phi, u_z)$ and $p$ are the velocity and pressure, $\mathbf f_s$ is the capillary (surface-tension)
force, concentrated on the interface through its surface delta function $\delta_s$, and $(\tilde\varrho, \tilde\mu) = (1, 1)$
in the liquid and $(\varrho, \mu)$ in the gas.

**Held clause: the sign of the capillary force.** The source prints $\mathbf f_s = +\chi\, \mathbf n\, \delta_s$ with
$\chi = \nabla \cdot \mathbf n$ the total curvature and $\mathbf n$ "the outward unit normal at the interface", without naming
the phase it points out of. The product $\chi\, \mathbf n$ does not change when $\mathbf n$ is reversed, and with
$\chi = \nabla \cdot \mathbf n$ it points away from the centre of curvature; integrated across the interface, that term would
make the pressure higher on the convex side, the opposite of the Young–Laplace jump. The source contains no passage that
settles its convention, so this page does not state the sign of $\mathbf f_s$; the remaining equations, groups and
boundary conditions are as printed. The dimensionless groups are

$$La = \frac{\rho_L \sigma a}{\mu_L^2}, \qquad \varrho = \frac{\rho_G}{\rho_L}, \qquad \mu = \frac{\mu_G}{\mu_L}, \qquad \lambda = \frac{L}{a}, \qquad \varepsilon = \frac{h}{a},$$

and the boundary conditions are periodicity in $z$, $\mathbf u(z = 0) = \mathbf u(z = \lambda)$, and no slip and no
penetration at the wall, $\mathbf u(r = 1) = 0$. The model describes airway closure by a liquid plug as the
Plateau–Rayleigh instability of the coating.

## Depends on

## Proof depends on

## Sources

- F. Romanò, H. Fujioka, M. Muradoglu and J. B. Grotberg, "Liquid plug formation in an airway closure model", *Physical Review Fluids* 4(9) (2019), 093103, <https://doi.org/10.1103/physrevfluids.4.093103>; PubMed Central author manuscript full text (JATS with MathML) read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC8074672/>, Section II, "Problem formulation" (geometry, initial interface position (1), capillary scaling, single-field equations (2a)–(2c), dimensionless groups (3), periodic and wall boundary conditions). The capillary term is printed in (2c) as $\chi \mathbf n \delta_s$ with the curvature and normal defined in the sentence after (2c); its sign is held for the reason given in the statement. The single-field formulation is standard (cited there); the paper's contribution is the numerical study of this configuration through and after coalescence, whose results are numerical and are not stated here.
