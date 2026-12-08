# Beale–Kato–Majda logarithmic Sobolev inequality

For every divergence-free three-dimensional velocity field in $H^s(\mathbb{R}^3)$ with $s > 5/2$, the supremum norm of the velocity gradient is controlled by the supremum norm of its vorticity up to a logarithmic factor of the higher Sobolev norm.

**Lemma (Beale–Kato–Majda).** Let $s > 5/2$ and let $u \in H^s(\mathbb{R}^3; \mathbb{R}^3)$ be divergence-free ($\nabla \cdot u = 0$) with vorticity $\omega := \nabla \times u$. Then there exists a constant $C = C(s) > 0$, independent of $u$, such that

$$
\|\nabla u\|_{L^\infty(\mathbb{R}^3)} \le C \left( 1 + \|\omega\|_{L^\infty(\mathbb{R}^3)} \left( 1 + \log^+ \frac{\|u\|_{H^s(\mathbb{R}^3)}}{\|\omega\|_{L^\infty(\mathbb{R}^3)}} \right) + \|\omega\|_{L^2(\mathbb{R}^3)} \right),
$$

where $\log^+(x) := \max(\log x, 0)$ for $x > 0$, and the logarithmic product is interpreted as $0$ when $\|\omega\|_{L^\infty(\mathbb{R}^3)} = 0$ (in which case $\omega \equiv 0$ and $u \equiv 0$ in $H^s(\mathbb{R}^3)$).

## Remarks

The proof splits the Biot–Savart singular integral kernel into an inner ball $|y| < \rho$ (controlled by $C \rho^\alpha \|u\|_{H^s}$ with $\alpha \in (0, \min(s - 5/2, 1))$ via Morrey embedding), an intermediate annulus $\rho \le |y| \le 1$ (contributing $C \|\omega\|_{L^\infty} \log(1/\rho)$), and an outer region $|y| > 1$ (controlled by $C \|\omega\|_{L^2}$), and then optimizes the cutoff radius $\rho \in (0, 1]$ (Beale, Kato, and Majda 1984, Section 2).

## Depends on

- [Biot–Savart law recovering velocity from vorticity](../../../../Physics/fluid-mechanics/rotational-fluid-motion/biot-savart-velocity-from-vorticity.md)

## Proof depends on

- [Biot–Savart law recovering velocity from vorticity](../../../../Physics/fluid-mechanics/rotational-fluid-motion/biot-savart-velocity-from-vorticity.md)

## Sources

- J. T. Beale, T. Kato, and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler equations*, Commun. Math. Phys. 94(1) (1984), 61–66, Section 2, [DOI:10.1007/bf01212349](https://doi.org/10.1007/bf01212349).
- A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press (2002), Chapter 3, Section 3.2.1, [DOI:10.1017/cbo9780511613203](https://doi.org/10.1017/cbo9780511613203).
