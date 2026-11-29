# Projected total mass of a circular double-lined binary

Two radial-velocity semiamplitudes and an orbital period determine the mass ratio and the total mass times the cube of the sine of the inclination, without fixing the inclination itself.

Take positive masses $m_1,m_2$, period $P>0$ and gravitational constant $G>0$. The circular Newtonian orbit has barycentric radii $a_1,a_2>0$, $m_1a_1=m_2a_2$ and separation $a=a_1+a_2$. Measure inclination $i$ between the orbital normal and the line of sight, choosing $0<i\leq\pi/2$. After subtracting systemic velocity, the semiamplitudes are $K_j=2\pi a_j\sin(i)/P$. With Kepler's law for the relative orbit and total mass, they satisfy

$$
\frac{m_2}{m_1}=\frac{K_1}{K_2},\qquad (m_1+m_2)\sin^3 i=\frac{P(K_1+K_2)^3}{2\pi G}.
$$

Thus the right-hand side of the second identity is a lower bound on total mass, attained edge-on. A face-on pair has zero projected semiamplitudes, so their ratio does not determine the mass ratio. Eccentric orbits require a different semiamplitude formula.

## Depends on

- [Kepler's third law for a circular orbit](../../classical-mechanics/gravitation-and-orbits/kepler-s-third-law-for-circular-orbits/kepler-third-law.md), with relative orbital radius and total mass.

## Proof depends on

- [Kepler's circular period relation](../../classical-mechanics/gravitation-and-orbits/kepler-s-third-law-for-circular-orbits/kepler-third-law.md).

## Expansion

Use the barycentre relation for the ratio. For the mass sum, add the two velocity amplitudes, cube, and use the period law to eliminate the cube of the separation. The trigonometric factor is at most one.

## Sources

- Andrew Fraknoi, David Morrison and Sidney C. Wolff, *Astronomy 2e* (OpenStax, 2022), [§18.2, masses from binary orbits, including the role of orientation](https://openstax.org/books/astronomy-2e/pages/18-2-measuring-stellar-masses). The identities specialize that argument to circular orbits.
