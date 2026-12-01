# Gravitational field and circular velocity of a spherical mass distribution

The Newtonian gravitational field of a spherically symmetric density at radius $r$ is that of the mass $M(<r)$ inside $r$ placed at the centre, so a circular orbit at radius $r$ has speed $v_c(r) = \sqrt{G M(<r)/r}$.

Let $G > 0$ and $\rho : [0, \infty) \to [0, \infty)$ be measurable, bounded on every compact subinterval of $(0, \infty)$, with $\int_0^\infty \rho(s) \min(s^2, 1)\, ds < \infty$, and let $M(<r) = 4\pi\int_0^r \rho(s)\, s^2\, ds$. Then for every $x \in \mathbb R^3$ with $x \ne 0$ the Newtonian field

$$g(x) = -G\int_{\mathbb R^3} \rho(|y|)\, \frac{x - y}{|x - y|^3}\, dy$$

converges absolutely and equals

$$g(x) = -\frac{G\, M(<|x|)}{|x|^3}\, x .$$

The field is radial and inward, the mass outside radius $r$ exerts no net force at radius $r$, and the circular velocity $v_c(r) = \sqrt{r\, |g(x)|}$, $|x| = r$, satisfies $v_c(r)^2 = G M(<r)/r$. The hypothesis allows infinite total mass, as for the singular isothermal sphere.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write the integral in spherical shells. A uniform shell of radius $s$ and mass $m$ produces the field $-G m\, x/|x|^3$ at $|x| > s$ and none at $|x| < s$ (Newton's two shell theorems, by direct integration over the sphere or by Gauss's law and symmetry). For fixed $x$, the absolute shell integrals are $O(1/|x|^2)$ for $s < |x|$, $O(1/s^2)$ for $s > |x|$, and only logarithmically singular at $s = |x|$, where $\rho$ is bounded, so the hypotheses make the double integral absolutely convergent and Fubini's theorem sums the shells.

## Sources

- J. Bovy, *Dynamics and Astrophysics of Galaxies*, open online textbook, [Section 2.2](https://galaxiesbook.org/chapters/I-01.-Gravitation_2-Spherical-systems:-Newton's-shell-theorems.html) (Newton's shell theorems).
- J. Bovy, *Dynamics and Astrophysics of Galaxies*, open online textbook, [Section 2.4](https://galaxiesbook.org/chapters/I-01.-Gravitation_4-Examples-of-spherical-potentials.html) (circular velocities of spherical potentials; power-law models).
