# Yudovich global well-posedness and double-exponential bound for 2D Euler

In two dimensions, bounded integrable initial vorticity with finite kinetic energy admits a unique global weak Euler solution, and smooth solutions on smooth bounded domains obey a double-exponential upper bound on vorticity gradient growth.

**Theorem (Yudovich; Wolibner).**

1. **Global existence and uniqueness on $\mathbb{R}^2$ (Albritton et al. 2024, Theorem 1.0.3):** For any $T > 0$ and initial vorticity $\omega_0 \in L^1(\mathbb{R}^2) \cap L^\infty(\mathbb{R}^2)$ whose Biot–Savart velocity satisfies $v_0 = K_2 * \omega_0 \in L^2(\mathbb{R}^2; \mathbb{R}^2)$, there is a unique distributional solution $\omega$ of the two-dimensional incompressible Euler equations $\partial_t \omega + (v \cdot \nabla)\omega = 0$ on $\mathbb{R}^2 \times [0, T]$ satisfying $\omega \in L^\infty([0, T]; L^1(\mathbb{R}^2) \cap L^\infty(\mathbb{R}^2))$ and $v = K_2 * \omega \in L^\infty([0, T]; L^2(\mathbb{R}^2; \mathbb{R}^2))$.
2. **Double-exponential vorticity-gradient upper bound (Kiselev–Šverák 2014, Theorem 2.1):** Let $D \subset \mathbb{R}^2$ be a bounded domain with smooth boundary and let $\omega_0 \not\equiv 0$ be smooth initial vorticity for the two-dimensional incompressible Euler equation on $D$ (with impermeable boundary $u \cdot \mathbf{n} = 0$ on $\partial D$). Then there exists a constant $C > 0$ depending only on $D$ such that for all $t \ge 0$,

$$
1 + \log\left( 1 + \frac{\|\nabla \omega(\cdot, t)\|_{L^\infty(D)}}{\|\omega_0\|_{L^\infty(D)}} \right) \le \left( 1 + \log\left( 1 + \frac{\|\nabla \omega_0\|_{L^\infty(D)}}{\|\omega_0\|_{L^\infty(D)}} \right) \right) \exp\left( C \|\omega_0\|_{L^\infty(D)} t \right).
$$

## Depends on

- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/inviscid-flow/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)
- [Biot–Savart law recovering velocity from vorticity](../../../../Physics/fluid-mechanics/inviscid-flow/rotational-fluid-motion/biot-savart-velocity-from-vorticity.md)

## Proof depends on

- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/inviscid-flow/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)
- [Biot–Savart law recovering velocity from vorticity](../../../../Physics/fluid-mechanics/inviscid-flow/rotational-fluid-motion/biot-savart-velocity-from-vorticity.md)

## Sources

- D. Albritton, E. Bruè, M. Colombo, C. De Lellis, V. Giri, M. Janisch, and H. Kwon, *Instability and Non-uniqueness for the 2D Euler Equations, after M. Vishik*, Annals of Mathematics Studies 219, Princeton University Press (2024), Theorem 1.0.3 in the post-acceptance preprint ([arXiv:2112.04943](https://arxiv.org/abs/2112.04943); book edition [DOI:10.1515/9780691257846](https://doi.org/10.1515/9780691257846)).
- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Theorem 2.1, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
- V. I. Yudovich, *Uniqueness theorem for the basic nonstationary problem in the dynamics of an ideal incompressible fluid*, Math. Res. Lett. 2(1) (1995), 27–38, [DOI:10.4310/mrl.1995.v2.n1.a4](https://doi.org/10.4310/mrl.1995.v2.n1.a4).
