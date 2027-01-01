# Uniqueness of the zero-revolution solution of Lambert's problem

Let $\mu>0$ and let $r_1,r_2\in\mathbb R^3$ be nonzero and not collinear. Fix a sense of motion in their
plane. Let $\Delta\nu\in(0,2\pi)$ be the angle from $r_1$ to $r_2$ measured in that sense.

For every $t>0$ there is exactly one simple Kepler arc $r$ on $[0,t]$ satisfying

$$
\ddot r=-\frac{\mu r}{\|r\|^3},\qquad r(0)=r_1,\qquad r(t)=r_2
$$

that sweeps $\Delta\nu$ in the chosen sense and first reaches $r_2$ at $t$. Uniqueness concerns the
motion on $[0,t]$.

For the parabolic transfer time $t_{\mathrm p}$ in that same sense, put $c=\|r_2-r_1\|$ and
$p=(\|r_1\|+\|r_2\|+c)/2$. Use the signed parameter $\lambda$ with $\lambda^2=(p-c)/p$,
positive for $\Delta\nu<\pi$ and negative for $\Delta\nu>\pi$. Define $t_{\mathrm p}$ by

$$
\sqrt{\frac{2\mu}{p^3}}\,t_{\mathrm p}=\frac{2}{3}(1-\lambda^3).
$$

The arc is elliptic if $t>t_{\mathrm p}$, parabolic if $t=t_{\mathrm p}$ and hyperbolic if $t<t_{\mathrm p}$.

## Depends on

- [Simple Kepler arcs and their two types](simple-kepler-arc.md)
- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Specific energy of a relative two-body state](../../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/specific-energy.md) for the elliptic, parabolic and hyperbolic cases (negative, zero and positive, respectively).

## Proof depends on

- [The two parabolic transfers and Euler’s flight times](parabolic-transfers.md)
- [Angular momentum parametrizes each simple arc family](angular-momentum-parameter.md)
- [The endpoint coordinate of a Kepler arc](endpoint-coordinate.md)
- [The endpoint coordinate parametrizes simple transfers](endpoint-parametrization.md)
- [Range and negative slope of the simple flight time](flight-time-slope.md)
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Negative energy in the endpoint coordinate](energy-in-endpoint-coordinate.md)
- [Position derivative of the embedded planar arc](../../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/has-deriv-at-spatial-position.md)
- [Inverse-square acceleration of the embedded planar arc](../../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/has-deriv-at-spatial-velocity-2.md)

## Sources

The count below is proved in units with $\mu=1$. The dimensional formulas specify the time convention;
a source stating the count and the conic comparison together for arbitrary $\mu>0$ is still needed.

- A. Albouy and A. J. Ureña, [*How many Keplerian arcs are there between two points of spacetime?*](https://arxiv.org/abs/2302.06013v1), Celestial Mechanics and Dynamical Astronomy 135 (2023), 18, §§2.1–2.2, (1) and proof of Proposition 2.3 (count for each type, parabolic times and infima over elliptic orbits), §§3.5–3.6, 4.5 and 8.1–8.2 (branches, energy and flight-time variation). The paper takes $\mu=1$.
- A. Albouy, [*Lambert’s Theorem: Geometry or Dynamics?*](https://arxiv.org/abs/1711.03049v3), Celestial Mechanics and Dynamical Astronomy 131 (2019), 40, §1 after (2), Definition 2, Lemma 2 and §2, Remark 6 (conic types, repeated passages and the two senses in unit gravity).
- D. Izzo, [*Revisiting Lambert’s Problem*](https://arxiv.org/abs/1403.2705v2), arXiv:1403.2705v2 (2014), §2.2, pp. 5–7, definition of dimensionless time and (21) (time convention with $\mu$ and the parabolic value, not the uniqueness proof).
- E. R. Lancaster and R. C. Blanchard, [*A Unified Form of Lambert’s Theorem*](https://ntrs.nasa.gov/api/citations/19690027552/downloads/19690027552.pdf), NASA TN D-5368 (1969), pp. 1–2, definitions following (15) on p. 4, (19)–(20) on p. 5 and pp. 6–7 (semiperimeter, normalized time with $\mu$, monotonicity for less than one turn and the division into conic types).
- J. E. Prussing and B. A. Conway, *Orbital Mechanics*, 2nd edition, Oxford University Press, 2013, for Lambert's problem (not read; unverified).
- R. R. Bate, D. D. Mueller, J. E. White and W. W. Saylor, *Fundamentals of Astrodynamics*, 2nd edition, Dover, 2020, for the Gauss and Lambert problems (not read; unverified).
