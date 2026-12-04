# Image charge for a point charge above a grounded conducting plane

A charge $q$ at height $a$ above a grounded plane has, above the plane, the potential of $q$ together with an image charge $-q$ at depth $a$; the induced surface charge totals $-q$ and pulls $q$ toward the plane with force $q^2/(4\pi\epsilon_0 (2a)^2)$.

Let $a > 0$, $q \in \mathbb R$, $s = (0, 0, a)$ and $s^* = (0, 0, -a)$, and on $H = \{x \in \mathbb R^3 : x_3 \ge 0\} \setminus \{s\}$ let

$$\phi(x) = \frac{q}{4\pi\epsilon_0}\Big(\frac{1}{|x - s|} - \frac{1}{|x - s^*|}\Big).$$

Then: $\phi$ is harmonic on $\{x_3 > 0\} \setminus \{s\}$; $\phi = 0$ on the plane $x_3 = 0$; $\phi(x) \to 0$ as $|x| \to \infty$; and $\phi - q/(4\pi\epsilon_0 |x - s|)$ extends harmonically to a neighbourhood of $s$. On the plane the field $E = -\nabla\phi$ is normal, with

$$E_3(x_1, x_2, 0) = -\frac{q a}{2\pi\epsilon_0 (a^2 + \varrho^2)^{3/2}}, \qquad \varrho^2 = x_1^2 + x_2^2,$$

so the surface charge $\sigma = \epsilon_0 E_3 = -qa/(2\pi (a^2 + \varrho^2)^{3/2})$ has total $\int_{\mathbb R^2} \sigma = -q$. The force on $q$ from the induced charge equals the Coulomb force of the image: magnitude $q^2/(4\pi\epsilon_0 (2a)^2)$, directed toward the plane.

## Depends on

None.

## Proof depends on

- [The function 1/|x| is harmonic on ℝ³ away from the origin](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/laplacian-inv-norm-eq-zero.md)

## Expansion

Harmonicity follows from that of $1/|x|$ and translation. On $x_3 = 0$ the two distances are equal. Differentiating gives each charge's normal field $-qa/(4\pi\epsilon_0 (a^2 + \varrho^2)^{3/2})$, which add. The total induced charge is $-qa \int_0^\infty \varrho (a^2 + \varrho^2)^{-3/2} d\varrho = -q$. The field of $\sigma$ in the upper half-space equals the field of the image there, which gives the force. That $\phi$ is the only potential with these properties is the uniqueness theorem of electrostatics on the half-space; the source takes it for granted.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 6-7 and Section 6-8, Eqs. (6.28)–(6.30); free online edition, California Institute of Technology, [Chapter 6](https://www.feynmanlectures.caltech.edu/II_06.html).
