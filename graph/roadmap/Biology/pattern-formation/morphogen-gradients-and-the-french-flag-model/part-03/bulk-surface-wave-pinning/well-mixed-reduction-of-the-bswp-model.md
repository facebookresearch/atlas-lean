# Well-mixed reduction of the BSWP model

This page is about solutions of the bulk-surface wave-pinning (BSWP) model that do not vary in space. It asks which ordinary differential equations these well-mixed solutions obey, and which scaled total they keep fixed.

**Model.** Let $\Omega \subset \mathbb{R}^d$ ($d = 2,3$) be a cell with smooth membrane $\Gamma = \partial\Omega$ and outward normal $\mathbf{n}$. A small GTPase switches between an inactive cytosolic form $b(\mathbf{x},t)$, diffusing in the bulk, and an active membrane-bound form $a(\mathbf{x},t)$, diffusing on the membrane. All reactions occur on $\Gamma$:

$$\partial_t b = D_b \Delta b \ \text{ in } \Omega, \qquad -D_b\, \mathbf{n}\cdot\nabla b = f(a,b) \ \text{ on } \Gamma, \qquad \partial_t a = D_a \Delta_\Gamma a + f(a,b) \ \text{ on } \Gamma,$$

where $\Delta$ is the Laplacian, $\Delta_\Gamma$ is the Laplace–Beltrami operator, $D_b \gg D_a > 0$ are the diffusion coefficients of $b$ and $a$, and

$$f(a,b) = \omega\Big(k_0 + \frac{\gamma a^n}{K^n + a^n}\Big) b - \beta a, \qquad \omega = \frac{|\Omega|}{|\Gamma|},$$

with $|\Omega|$ the volume of the cell, $|\Gamma|$ the area of its membrane, basal and cooperative activation rates $k_0, \gamma > 0$, Hill coefficient $n$ (typically $n = 2$), half-saturation $K > 0$ and inactivation rate $\beta > 0$. The total mass is $M(t) = \int_\Omega b(\mathbf{x},t)\, d\mathbf{x} + \int_\Gamma a(\mathbf{x},t)\, ds$, and $M_0$ is its fixed value, set by the initial conditions. A spatially homogeneous solution is one with $a(\mathbf{x},t) = a_g(t)$ for all $\mathbf{x}$ on $\Gamma$ and $b(\mathbf{x},t) = b_g(t)$ for all $\mathbf{x}$ in $\Omega$. A dot denotes the derivative in time.

**Proposition.** *Well-mixed reduction.* Spatially homogeneous solutions $a_g(t), b_g(t)$ satisfy $\dot a_g = f(a_g, b_g)$, $\omega \dot b_g = -f(a_g, b_g)$, with conserved scaled total $a_g/\omega + b_g = M_0/|\Omega|$.

## Remarks

The source's claims beyond the statement above. The bulk geometry enters through $\omega$, which is largest for round cells, so activation is favoured in resting cells (Cusseddu, Edelstein-Keshet, Mackenzie and Portet 2018, Section 2).

## Sources

- D. Cusseddu, L. Edelstein-Keshet, J. A. Mackenzie and S. Portet, "A coupled bulk-surface model for cell polarisation", arXiv:1809.04535 (2018), Section 2 (model, Theorem 2.1), Section 4.1 (well-mixed model), <https://doi.org/10.48550/arXiv.1809.04535>.
