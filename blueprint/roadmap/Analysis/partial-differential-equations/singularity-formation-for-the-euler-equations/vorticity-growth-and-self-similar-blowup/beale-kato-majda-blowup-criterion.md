# Beale–Kato–Majda vorticity blow-up criterion for 3D Euler

A smooth $H^s(\mathbb{R}^3)$ ($s > 5/2$) solution of the three-dimensional incompressible Euler equations breaks down at a finite time $T_*$ if and only if the time integral of the maximum vorticity norm diverges as $t \uparrow T_*$.

**Theorem (Beale–Kato–Majda).** Let $s > 5/2$, $T_* \in (0, \infty)$, and let $u \in C([0, T_*); H^s(\mathbb{R}^3; \mathbb{R}^3)) \cap C^1([0, T_*); H^{s-1}(\mathbb{R}^3; \mathbb{R}^3))$ be a strong solution of the three-dimensional incompressible Euler equations with vorticity $\omega = \nabla \times u$.

1. **Continuation criterion:** If

$$
\int_0^{T_*} \|\omega(t)\|_{L^\infty(\mathbb{R}^3)} \, dt < \infty,
$$

then $\sup_{t \in [0, T_*)} \|u(t)\|_{H^s(\mathbb{R}^3)} < \infty$ and $u$ extends uniquely to an $H^s(\mathbb{R}^3)$ solution on $[0, T_* + \delta]$ for some $\delta > 0$.
2. **Necessary blow-up condition:** Equivalently, if $[0, T_*)$ is the maximal interval of $H^s$ existence with $T_* < \infty$, then

$$
\int_0^{T_*} \|\omega(t)\|_{L^\infty(\mathbb{R}^3)} \, dt = +\infty.
$$

## Depends on

- [Beale–Kato–Majda logarithmic Sobolev inequality](beale-kato-majda-logarithmic-sobolev-inequality.md)
- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Proof depends on

- [Beale–Kato–Majda logarithmic Sobolev inequality](beale-kato-majda-logarithmic-sobolev-inequality.md)
- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Sources

- J. T. Beale, T. Kato, and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler equations*, Commun. Math. Phys. 94(1) (1984), 61–66, Main Theorem, [DOI:10.1007/bf01212349](https://doi.org/10.1007/bf01212349).
- A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press (2002), Chapter 3, Theorem 3.6, [DOI:10.1017/cbo9780511613203](https://doi.org/10.1017/cbo9780511613203).
