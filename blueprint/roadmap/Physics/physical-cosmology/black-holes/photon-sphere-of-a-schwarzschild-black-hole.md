# Photon sphere of a Schwarzschild black hole

Light can circle a Schwarzschild black hole only at $r = 3M$, three halves of the horizon radius. These circular orbits are unstable, and a light ray from infinity is captured exactly when its impact parameter is below $3\sqrt3\,M$.

Use [the Schwarzschild metric](schwarzschild-metric.md) of mass $M > 0$ in geometric units on the exterior $r > 2M$. By spherical symmetry consider null geodesics in the equatorial plane $\theta = \pi/2$, with affine parameter $\lambda$ and the conserved quantities $E = (1 - 2M/r)\, \dot t > 0$ and $L = r^2 \dot\varphi$. They satisfy

$$
\dot r^2 + V_L(r) = E^2, \qquad V_L(r) = \Big(1 - \frac{2M}{r}\Big) \frac{L^2}{r^2} .
$$

1. For $L \neq 0$, $V_L$ is increasing on $(2M, 3M]$ and decreasing on $[3M, \infty)$, with maximum $V_L(3M) = L^2 / (27 M^2)$ and $V_L''(3M) < 0$.
2. A null geodesic with $L \neq 0$ has constant $r$ if and only if $r = 3M$ and $E^2 = L^2/(27M^2)$. The circular orbit is unstable: nearby null geodesics with $E^2 = V_L(3M)$ move away from it in at least one direction of $\lambda$.
3. Let $b = |L| / E$ be the impact parameter of a null geodesic coming in from $r = \infty$. If $b > 3\sqrt3\, M$ it reaches a minimal radius $r_{\min} > 3M$, the largest root of $r^3 - b^2 r + 2 M b^2 = 0$, and returns to infinity; if $b < 3\sqrt3\, M$ it reaches every $r \in (2M, \infty)$ and crosses $r = 2M$; if $b = 3\sqrt3\, M$ it approaches $r = 3M$ as $\lambda \to \infty$.

In SI units the photon sphere is at $r = 3GM/c^2$ and the critical impact parameter is $3\sqrt3\, GM/c^2$; radial null geodesics, $L = 0$, are not bound by any barrier.

## Depends on

- [Schwarzschild metric](schwarzschild-metric.md): the metric whose null geodesics are studied

## Proof depends on

- [Schwarzschild metric](schwarzschild-metric.md): the conserved quantities from the Killing fields $\partial_t$ and $\partial_\varphi$, and the null condition

## Expansion

The null condition $g(\dot x, \dot x) = 0$ with $\theta = \pi/2$ and the two conserved quantities gives the radial equation. Then $V_L'(r) = L^2 (6M - 2r) / r^4$, which vanishes only at $r = 3M$, and $V_L''(3M) = -2L^2/(81 M^4) < 0$. Part 3: the energy equation $E^2 = V_L(r)$, equivalently the cubic, has a root in $[3M, \infty)$ iff $E^2 \le \max V_L$, that is $b^2 \ge 27 M^2$. For $b > 3\sqrt3\, M$ its largest root $r_{\min} > 3M$ is simple, $V_L'(r_{\min}) < 0$, so it is an attained turning point at which $\dot r$ changes sign. For $b = 3\sqrt3\, M$ the root is the double root $r = 3M$, the unstable circular orbit; an incoming ray approaches it only as $\lambda \to \infty$ and never attains it. Subgoals for an expansion: the first integrals of geodesics from Killing fields, the effective-potential analysis, and the asymptotic approach to an unstable equilibrium of the one-dimensional system.

## Sources

- D. Tong, [*General Relativity*](https://www.damtp.cam.ac.uk/user/tong/gr/gr.pdf), Cambridge Part III lecture notes (2019), §1.3.5, Eqs. (1.52)–(1.53): the null effective potential, the photon sphere at $r = 3GM/c^2$ on its maximum, its instability, and capture versus scattering according to whether $E$ exceeds the barrier.
- C. G. Darwin, "The gravity field of a particle", *Proceedings of the Royal Society of London A* 249 (1959), 180–194. [doi:10.1098/rspa.1959.0015](https://doi.org/10.1098/rspa.1959.0015)
- L. Susskind and A. Cabannes, *General Relativity: The Theoretical Minimum*, Basic Books, New York, 2023, ISBN 978-1-5416-0177-2, Lecture 6 (black holes; light rays orbiting a black hole). [publisher series page](https://www.hachettebookgroup.com/series/the-theoretical-minimum/)
- L. Susskind, The Theoretical Minimum, General Relativity (Fall 2012), lecture 6, "Black holes". [lecture page](https://theoreticalminimum.com/courses/general-relativity/2012/fall/lecture-6)
