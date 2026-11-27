# Riemann theta functions with characteristics

Let $g \ge 1$, let $\tau = X + iY$ be a point of the
[Siegel upper half space](siegel-upper-half-space.md) $\mathfrak{S}_g$, and let $z = x + iy \in
\mathbb{C}^g$, with $X, Y$ real matrices and $x, y \in \mathbb{R}^g$; vectors are columns. The
**Riemann theta function** is

$$\theta(\tau, z) = \sum_{n \in \mathbb{Z}^g} \exp\bigl( i\pi \, {}^t n \, \tau \, n + 2 i \pi \,
{}^t n \, z \bigr),$$

and for $m_1, m_2 \in \mathbb{R}^g$ the **theta function with characteristic** $(m_1, m_2)$ is

$$\theta_{(m_1, m_2)}(\tau, z) = \sum_{n \in \mathbb{Z}^g} \exp\bigl( i\pi \, {}^t(n + m_1) \, \tau
\, (n + m_1) + 2 i \pi \, {}^t(n + m_1) (z + m_2) \bigr),$$

so that $\theta_{(0, 0)} = \theta$. The series converge absolutely, since the absolute value of the
term of index $n$ in the first series is $\exp(-\pi \, {}^t n Y n - 2\pi \, {}^t n y)$ and $Y$ is
positive definite. Their **norms** are

$$\lVert \theta \rVert(\tau, z) = \det(Y)^{1/4} \exp\bigl( -\pi \, {}^t y \, Y^{-1} y \bigr)
\, |\theta(\tau, z)|, \qquad \lVert \theta_{(m_1, m_2)} \rVert(\tau, 0) = \det(Y)^{1/4} \,
|\theta_{(m_1, m_2)}(\tau, 0)|.$$

Pazuki introduces these norms as invariant under the action of the symplectic group. The theta
constants $\theta_{(m_1, m_2)}(\tau, 0)$, $m_1, m_2 \in \{0, \frac{1}{r}, \dots, \frac{r -
1}{r}\}^g$, are the projective coordinates of the point that defines the
[theta height](theta-height.md) of level $r$.

## Depends on

- [Siegel upper half space and Siegel's fundamental domain](siegel-upper-half-space.md), for
  $\mathfrak{S}_g$

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: §2.1, pp. 24–25 (the theta functions and their norms);
  §2.3.4, p. 30 (the theta constants); the numbering agrees with arXiv:0907.1458v2.
