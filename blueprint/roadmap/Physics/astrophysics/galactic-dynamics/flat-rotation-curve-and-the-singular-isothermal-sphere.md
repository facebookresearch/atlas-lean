# A spherical system has a flat rotation curve exactly when its density falls as the inverse square of radius

For a spherically symmetric mass distribution, the circular velocity is a constant $v_0$ on $(0, R)$ if and only if the density is $v_0^2/(4\pi G r^2)$ there; the singular isothermal sphere is the case $R = \infty$.

Let $G > 0$, $R \in (0, \infty]$, $v_0 > 0$, and let $\rho$ and $M(<r)$ be as for the circular velocity of a spherical mass distribution. Then the following are equivalent:

1. $v_c(r) = v_0$ for all $r \in (0, R)$;
2. $M(<r) = v_0^2\, r/G$ for all $r \in (0, R)$;
3. $\rho(r) = \dfrac{v_0^2}{4\pi G r^2}$ for almost every $r \in (0, R)$.

For $R = \infty$ this density is the singular isothermal sphere, written $\rho(r) = \sigma^2/(2\pi G r^2)$ with $\sigma = v_0/\sqrt 2$ the velocity dispersion of its isothermal distribution function; its total mass is infinite. A rotation curve measured on $(0, R)$ fixes $M(<r)$ there only under the assumption of spherical symmetry.

## Depends on

- [Gravitational field and circular velocity of a spherical mass distribution](circular-velocity-of-a-spherical-mass-distribution.md)

## Proof depends on

- [Gravitational field and circular velocity of a spherical mass distribution](circular-velocity-of-a-spherical-mass-distribution.md)

## Expansion

Items 1 and 2 are equivalent by $v_c^2 = G M(<r)/r$. The function $M(<r)$ is absolutely continuous on $[0, r]$ with derivative $4\pi\rho(r)r^2$ almost everywhere, and $M(<r) \to 0$ as $r \to 0$; so 2 implies 3 by differentiation, and 3 implies 2 by integration from $0$. The integrability hypothesis holds for $v_0^2/(4\pi G r^2)$ on all of $(0, \infty)$.

## Sources

- J. Bovy, *Dynamics and Astrophysics of Galaxies*, open online textbook, [Section 2.4](https://galaxiesbook.org/chapters/I-01.-Gravitation_4-Examples-of-spherical-potentials.html) (circular velocities of spherical potentials; power-law models).
