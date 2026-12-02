# Electric field of a uniformly charged ball

A ball of radius $R$ carrying total charge $Q$ spread with uniform density has the field $Qx/(4\pi\epsilon_0 R^3)$ inside and, outside, the field of a point charge $Q$ at its centre.

Let $R > 0$, $Q \in \mathbb R$ and $\epsilon_0 > 0$, and let $\rho = 3Q/(4\pi R^3)$ on the closed ball $\overline B(0, R) \subset \mathbb R^3$ and $\rho = 0$ outside it. The Coulomb field and potential of $\rho$ are

$$E(x) = \frac{1}{4\pi\epsilon_0} \int_{\mathbb R^3} \rho(y)\, \frac{x - y}{|x - y|^3}\, dy, \qquad \phi(x) = \frac{1}{4\pi\epsilon_0} \int_{\mathbb R^3} \frac{\rho(y)}{|x - y|}\, dy,$$

both absolutely convergent for every $x \in \mathbb R^3$, since $|x - y|^{-2}$ is locally integrable in three dimensions. Then

$$E(x) = \frac{Q}{4\pi\epsilon_0 R^3}\, x \quad (|x| \le R), \qquad E(x) = \frac{Q}{4\pi\epsilon_0}\, \frac{x}{|x|^3} \quad (|x| \ge R),$$

$$\phi(x) = \frac{Q}{8\pi\epsilon_0 R} \Big(3 - \frac{|x|^2}{R^2}\Big) \quad (|x| \le R), \qquad \phi(x) = \frac{Q}{4\pi\epsilon_0 |x|} \quad (|x| \ge R),$$

the two formulas agreeing on the sphere $|x| = R$; $\phi$ is continuously differentiable with $E = -\nabla \phi$ everywhere. Inside, $E = \rho x / (3\epsilon_0)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Split $\rho$ into thin concentric shells. A uniform spherical shell of radius $s$ produces, by direct integration over the sphere (or by Gauss's law and spherical symmetry), the field of a point charge at the centre for $|x| > s$ and no field for $|x| < s$. Summing the shells of radius $s \le |x|$ gives the charge $Q \min(1, |x|^3/R^3)$ acting as if at the origin, which is both formulas for $E$; integrating $-E$ radially from infinity gives $\phi$. The gravitational counterpart, a uniform ball of mass, has the same radial profile.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 4-7, Eq. (4.39) (exterior field); free online edition, California Institute of Technology, [Chapter 4](https://www.feynmanlectures.caltech.edu/II_04.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 5-7, Eq. (5.7) (interior field $E = \rho r / 3\epsilon_0$); free online edition, California Institute of Technology, [Chapter 5](https://www.feynmanlectures.caltech.edu/II_05.html).
