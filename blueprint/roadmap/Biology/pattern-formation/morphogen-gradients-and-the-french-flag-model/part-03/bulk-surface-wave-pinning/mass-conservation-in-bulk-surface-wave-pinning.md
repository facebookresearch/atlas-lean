# Mass conservation in bulk-surface wave pinning

This page is about the total amount of GTPase in a cell under the bulk-surface wave-pinning model. In this model an inactive form diffuses in the cell interior and an active form diffuses on the membrane. It asks how the total of the two forms changes in time.

**Model.** Let $\Omega \subset \mathbb{R}^d$ ($d = 2,3$) be a cell with smooth membrane $\Gamma = \partial\Omega$ and outward normal $\mathbf{n}$. A small GTPase switches between an inactive cytosolic form $b(\mathbf{x},t)$, diffusing in the bulk, and an active membrane-bound form $a(\mathbf{x},t)$, diffusing on the membrane. All reactions occur on $\Gamma$:

$$\partial_t b = D_b \Delta b \ \text{ in } \Omega, \qquad -D_b\, \mathbf{n}\cdot\nabla b = f(a,b) \ \text{ on } \Gamma, \qquad \partial_t a = D_a \Delta_\Gamma a + f(a,b) \ \text{ on } \Gamma,$$

where $\Delta$ is the Laplacian, $\Delta_\Gamma$ is the Laplace–Beltrami operator, $D_b \gg D_a > 0$ are the diffusion coefficients of $b$ and $a$, and

$$f(a,b) = \omega\Big(k_0 + \frac{\gamma a^n}{K^n + a^n}\Big) b - \beta a, \qquad \omega = \frac{|\Omega|}{|\Gamma|},$$

with $|\Omega|$ the volume of the cell, $|\Gamma|$ the area of its membrane, basal and cooperative activation rates $k_0, \gamma > 0$, Hill coefficient $n$ (typically $n = 2$), half-saturation $K > 0$ and inactivation rate $\beta > 0$. Here $d\mathbf{x}$ is the volume element on $\Omega$, $ds$ is the area element on $\Gamma$, and $M_0$ is a fixed number set by the initial conditions: the total amount of $a + b$ in the cell.

**Proposition.** *Conservation of mass.* For every solution, $M(t) = \int_\Omega b(\mathbf{x},t)\, d\mathbf{x} + \int_\Gamma a(\mathbf{x},t)\, ds = M_0 \quad \text{for all } t \ge 0.$

## Expansion

Integrating the bulk equation over $\Omega$ and using the divergence theorem with the Robin condition gives $\frac{d}{dt}\int_\Omega b = -\int_\Gamma f$, while integrating the surface equation over the closed manifold $\Gamma$ gives $\frac{d}{dt}\int_\Gamma a = \int_\Gamma f$; they cancel.

## Sources

- D. Cusseddu, L. Edelstein-Keshet, J. A. Mackenzie and S. Portet, "A coupled bulk-surface model for cell polarisation", arXiv:1809.04535 (2018), Section 2.1, Proposition 2.1, <https://doi.org/10.48550/arXiv.1809.04535>.
