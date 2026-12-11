# Beale–Kato–Majda vorticity blow-up criterion for 3D Euler

For an integer $s \ge 3$, a strong $H^s(\mathbb{R}^3)$ solution of the three-dimensional incompressible Euler equations fails to extend past a finite time $T^*$ only if the time integral of the $L^\infty$ vorticity norm diverges as $t \uparrow T^*$.

**Theorem (Beale–Kato–Majda).** Let $s \ge 3$ be an integer, and let $u \in C([0, T); H^s(\mathbb{R}^3; \mathbb{R}^3)) \cap C^1([0, T); H^{s-1}(\mathbb{R}^3; \mathbb{R}^3))$ be a solution of the three-dimensional incompressible Euler equations on $\mathbb{R}^3$ with vorticity $\omega = \nabla \times u$. Suppose there exists a finite time $T^* > 0$ such that the solution cannot be continued in the class $C([0, T]; H^s(\mathbb{R}^3)) \cap C^1([0, T]; H^{s-1}(\mathbb{R}^3))$ to $T = T^*$. If $T^*$ is the first such time, then

$$
\int_0^{T^*} \|\omega(\cdot, t)\|_{L^\infty(\mathbb{R}^3)} \, dt = +\infty.
$$

Equivalently, if $\int_0^{T^*} \|\omega(\cdot, t)\|_{L^\infty(\mathbb{R}^3)} \, dt < \infty$, then $\|u(\cdot, t)\|_{H^s(\mathbb{R}^3)}$ remains uniformly bounded for $t < T^*$, so the solution can be continued in this class to $T = T^*$, contradicting the choice of $T^*$.

## Depends on

- [Beale–Kato–Majda logarithmic Sobolev inequality](beale-kato-majda-logarithmic-sobolev-inequality.md)
- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Proof depends on

- [Beale–Kato–Majda logarithmic Sobolev inequality](beale-kato-majda-logarithmic-sobolev-inequality.md)
- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Sources

- T. Chen and N. Pavlović, *A Lower Bound on Blowup Rates for the 3D Incompressible Euler Equation and a Single Exponential Beale–Kato–Majda Type Estimate*, Commun. Math. Phys. 314(1) (2012), 265–280, Section 1, Theorem 1.1, [DOI:10.1007/s00220-012-1523-y](https://doi.org/10.1007/s00220-012-1523-y) (author copy: [arXiv:1107.0435v3](https://arxiv.org/abs/1107.0435v3)).
- P. Constantin, *Euler and Navier–Stokes equations*, Publ. Mat. 52(2) (2008), 235–265, Section 5, [DOI:10.5565/publmat_52208_01](https://doi.org/10.5565/publmat_52208_01).
- J. T. Beale, T. Kato, and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler equations*, Commun. Math. Phys. 94(1) (1984), 61–66, [DOI:10.1007/bf01212349](https://doi.org/10.1007/bf01212349).
