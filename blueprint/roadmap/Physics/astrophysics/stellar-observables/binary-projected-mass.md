# Projected total mass of a circular double-lined binary

Two radial-velocity semiamplitudes and an orbital period determine the mass ratio and the total mass times the cube of the sine of the inclination, without fixing the inclination itself.

Take positive masses $m_1,m_2$ and $G>0$. Let the two barycentric radii satisfy $a_1,a_2>0$ and $m_1a_1=m_2a_2$. Assume the relative planar position and velocity satisfy the [circular-orbit premises](../../classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/is-circular-orbit.md) at radius $a=a_1+a_2$ with gravitational parameter $\mu=G(m_1+m_2)$. At any time $t$, set $P=2\pi a/|v(t)|$; the circular-orbit period law gives $P^2=4\pi^2 a^3/[G(m_1+m_2)]$. Let $0<i\leq\pi/2$ be the angle between the orbit normal and the line of sight. After subtracting systemic velocity, the radial-velocity semiamplitudes are $K_j=2\pi a_j\sin(i)/P$. Then

$$
\frac{m_2}{m_1}=\frac{K_1}{K_2},\qquad (m_1+m_2)\sin^3 i=\frac{P(K_1+K_2)^3}{2\pi G}.
$$

Thus the right-hand side of the second identity is a lower bound on total mass, attained edge-on. A face-on pair has zero projected semiamplitudes, so their ratio does not determine the mass ratio. Eccentric orbits require a different semiamplitude formula.

## Expansion

Use the barycentre relation for the ratio. For the mass sum, add the two velocity amplitudes, cube, and use the period law to eliminate the cube of the separation. The trigonometric factor is at most one.

Statement prerequisites:

- [Premises of a circular relative orbit](../../classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/is-circular-orbit.md).

Proof prerequisites:

- [The squared period of a circular orbit](../../classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/period-sq.md).

## Sources

- Andrew Fraknoi, David Morrison and Sidney C. Wolff, *Astronomy 2e* (OpenStax, 2022), [§18.2, masses from binary orbits, including the role of orientation](https://openstax.org/books/astronomy-2e/pages/18-2-measuring-stellar-masses). The identities specialize that argument to circular orbits.
