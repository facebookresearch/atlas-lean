# Beale–Kato–Majda logarithmic Sobolev inequality

For an $H^s(\mathbb{R}^3)$ ($s \ge 3$ integer) solution of the three-dimensional incompressible Euler equations, the supremum norm of the velocity gradient matrix is bounded by the supremum norm of the vorticity up to a logarithmic factor of $\|u\|_{H^3}$ plus the $L^2$ norm of the vorticity.

**Lemma (Beale–Kato–Majda; Chen–Pavlović, Eq. (1.8)).** Let $s \ge 3$ be an integer, and let $u \in C([0, T); H^s(\mathbb{R}^3; \mathbb{R}^3)) \cap C^1([0, T); H^{s-1}(\mathbb{R}^3; \mathbb{R}^3))$ be a solution of the three-dimensional incompressible Euler equations on $\mathbb{R}^3$ with vorticity $\omega := \nabla \times u$ and velocity gradient matrix $Du = [\partial_i u_j]_{1 \le i,j \le 3}$. There exists a universal constant $C > 0$ such that for all $t \in [0, T)$,

$$
\|Du(\cdot, t)\|_{L^\infty(\mathbb{R}^3)} \le C \left( 1 + \left( 1 + \log^+ \|u(\cdot, t)\|_{H^3(\mathbb{R}^3)} \right) \|\omega(\cdot, t)\|_{L^\infty(\mathbb{R}^3)} + \|\omega(\cdot, t)\|_{L^2(\mathbb{R}^3)} \right),
$$

where $\log^+(x) := \max(\log x, 0)$ for $x > 0$ (and $0$ when $x = 0$).

## Depends on

- [Biot–Savart law recovering velocity from vorticity](../../../../Physics/fluid-mechanics/rotational-fluid-motion/biot-savart-velocity-from-vorticity.md)

## Proof depends on

- [Biot–Savart law recovering velocity from vorticity](../../../../Physics/fluid-mechanics/rotational-fluid-motion/biot-savart-velocity-from-vorticity.md)

## Sources

- T. Chen and N. Pavlović, *A Lower Bound on Blowup Rates for the 3D Incompressible Euler Equation and a Single Exponential Beale–Kato–Majda Type Estimate*, Commun. Math. Phys. 314(1) (2012), 265–280, Section 1, Eq. (1.8), [DOI:10.1007/s00220-012-1523-y](https://doi.org/10.1007/s00220-012-1523-y) (author copy: [arXiv:1107.0435v3](https://arxiv.org/abs/1107.0435v3)).
- J. T. Beale, T. Kato, and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler equations*, Commun. Math. Phys. 94(1) (1984), 61–66, [DOI:10.1007/bf01212349](https://doi.org/10.1007/bf01212349).
