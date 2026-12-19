# Scalar Auxiliary Variable (SAV) reformulation of gradient flows

Given a gradient-flow free energy $E(u) = \frac{1}{2}(u, \mathcal{L} u) + E_1(u)$ whose nonlinear part is bounded below ($E_1(u) + C_0 > 0$), introducing the single scalar variable $r(t) = \sqrt{E_1(u(t)) + C_0}$ converts the PDE into an equivalent system whose modified energy is purely quadratic in $(u, r)$.

Let $\Omega \subset \mathbb{R}^d$ be a bounded domain (or periodic torus), let $(\cdot, \cdot)$ denote the $L^2(\Omega)$ inner product, let $\mathcal{L}$ be a symmetric nonnegative linear differential operator (e.g., $\mathcal{L} = -\varepsilon^2 \Delta$ for Allen–Cahn and Cahn–Hilliard), and let $\mathcal{G}$ be a symmetric positive-definite mobility operator ($\mathcal{G} = I$ for Allen–Cahn; $\mathcal{G} = -\Delta$ on zero-mean functions for Cahn–Hilliard). Suppose the free energy splits as

$$
E(u) = \frac{1}{2} (u, \mathcal{L} u) + E_1(u),
$$

where the nonlinear energy $E_1(u)$ is bounded from below so that for a fixed constant $C_0 > 0$,

$$
E_1(u) + C_0 > 0 \qquad \text{for all admissible } u.
$$

**(1) Scalar auxiliary variable and equivalent PDE system.** Define the scalar auxiliary variable $r(t) = \sqrt{E_1(u(t)) + C_0} > 0$ and the normalized variational derivative $b(u) = E_1'(u) / \sqrt{E_1(u) + C_0}$. The gradient flow $u_t = -\mathcal{G}(\mathcal{L} u + E_1'(u))$ is rewritten as the coupled system for $(u, \mu, r)$:

$$
u_t = -\mathcal{G} \mu, \qquad \mu = \mathcal{L} u + \frac{r(t)}{\sqrt{E_1(u) + C_0}}\, E_1'(u), \qquad r_t = \frac{1}{2\sqrt{E_1(u) + C_0}} \int_\Omega E_1'(u)\, u_t\,dx,
$$

with initial condition $r(0) = \sqrt{E_1(u(0)) + C_0}$.

**(2) Equivalence and quadratic modified energy.** Integrating $r_t = \frac{d}{dt}\sqrt{E_1(u) + C_0}$ preserves the algebraic invariant $r(t) = \sqrt{E_1(u(t)) + C_0}$ along smooth solutions, so the SAV system is equivalent to the original gradient flow and obeys the exact quadratic modified-energy law

$$
\widetilde{E}(u, r) = \frac{1}{2} (u, \mathcal{L} u) + r^2 - C_0, \qquad \frac{d}{dt} \widetilde{E}(u(t), r(t)) = -(\mathcal{G} \mu, \mu) \le 0.
$$

## Depends on

- [Ginzburg–Landau free energy and phase-field gradient flows](../../../../partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/diffusive-energy/phase-field-gradient-flows/ginzburg-landau-free-energy-and-phase-field-flows.md)

## Proof depends on

None.

## Sources

- [J. Shen, J. Xu and J. Yang, *The scalar auxiliary variable (SAV) approach for gradient flows*, J. Comput. Phys. 353 (2018), 407–416](https://doi.org/10.1016/j.jcp.2017.10.021), Section 3.
- [J. Shen, J. Xu and J. Yang, *A New Class of Efficient and Robust Energy Stable Schemes for Gradient Flows*, SIAM Review 61(3) (2019), 474–506](https://doi.org/10.1137/17m1150153), Section 2.1.
