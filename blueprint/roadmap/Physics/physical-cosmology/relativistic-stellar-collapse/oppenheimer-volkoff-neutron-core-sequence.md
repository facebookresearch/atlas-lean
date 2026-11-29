# Oppenheimer–Volkoff sequence of ideal neutron cores

For a cold ideal neutron gas in general relativity, static spherical stars form a one-parameter sequence labeled by the central Fermi momentum. The mass rises to about $0.710$ solar masses at radius about $9.16$ km, then falls and oscillates toward a limit, so no static configuration of this matter is heavier.

Model assumption: a static, spherically symmetric, cold star in general relativity, described by the Tolman–Oppenheimer–Volkoff equations for a perfect fluid with the barotropic equation of state $p = P(\varepsilon)$ of [the cold ideal neutron gas](ideal-neutron-gas-equation-of-state.md), with a regular centre; the radius is the first zero of the pressure and the mass is the gravitational mass there. The equations themselves are a prerequisite this node does not restate (see Expansion). Label the central state by $t_0 > 0$, the gas parameter at the centre, so the central energy density is $\varepsilon(t_0)$. Write $R(t_0)$ for the radius and $M(t_0)$ for the gravitational mass. Constants: CODATA 2018 values of the neutron mass, $\hbar$, $G$, $c$, and $M_\odot = 1.98847 \times 10^{30}$ kg.

1. For every $t_0 > 0$ there is a unique regular solution; $R(t_0) < \infty$ and $2GM/(Rc^2) < 1$. $M$ and $R$ depend continuously on $t_0$, and $M \to 0$, $R \to \infty$ as $t_0 \to 0$.
2. $M$ attains a global maximum $M_{\mathrm{OV}}$ at a unique $t_0^\ast \in (2.9, 3.2)$; $|M_{\mathrm{OV}} - 0.710\,M_\odot| < 0.001\,M_\odot$, $|R(t_0^\ast) - 9.16\ \mathrm{km}| < 0.01$ km, and $\varepsilon(t_0^\ast)/c^2 \in (4.0, 4.4) \times 10^{15}$ g/cm³. $M$ is strictly increasing on $(0, t_0^\ast]$.
3. $M(t_0) \to M_\infty$ as $t_0 \to \infty$ with $|M_\infty - 0.425\,M_\odot| < 0.001\,M_\odot$, and $M(t_0) - M_\infty$ changes sign infinitely often. On $(t_0^\ast, \infty)$ the infimum of $M$ is a local minimum $M_1$ with $|M_1 - 0.368\,M_\odot| < 0.001\,M_\odot$, attained near $t_0 = 7.9$.
4. Consequently a static configuration of mass $\mu$ exists for no $\mu > M_{\mathrm{OV}}$, for exactly one $t_0$ when $0 < \mu < M_1$, and for at least two values of $t_0$ when $M_1 < \mu < M_{\mathrm{OV}}$.

## Depends on

- [Equation of state of a cold ideal neutron gas](ideal-neutron-gas-equation-of-state.md)

## Proof depends on

- [Equation of state of a cold ideal neutron gas](ideal-neutron-gas-equation-of-state.md)

## Expansion

This node is the ideal-neutron-gas instance of the general maximum-mass statement for cold stars proposed with the stellar-structure pages in https://github.com/facebookresearch/atlas-lean/pull/12387; it does not restate the TOV system, which that proposal owns and plans as a page of its own. The gas satisfies that statement's hypotheses: $P$ is increasing, $0 < dP/d\varepsilon < 1/3$, and it is a polytrope of index $3/2$ at low density. A good expansion adds:

0. **The TOV equation** as a page, the static spherically symmetric reduction of the Einstein equation with a perfect fluid, and the general maximum-mass page; this node then lists both under its dependency sections.
1. **Existence and finite radius** for each $t_0$, the general result planned with the TOV page, specialized here; part 1 then follows, with $M \to 0$ from the Newtonian, index-$3/2$ limit.
2. **Validated numerics for part 2**: an interval-arithmetic enclosure of the TOV solution with this equation of state, integrated in the variable $t$ from the centre (where a series start is needed) to the surface (where $dp/dt$ vanishes to fourth order), on a grid of $t_0$ fine enough to enclose $t_0^\ast$ and to certify $dM/dt_0 > 0$ on $(0, t_0^\ast)$.
3. **The singular solution for part 3**: for $p = \varepsilon/3$, $m(r) = 3r/14$ and $\varepsilon = 3/(56\pi r^2)$ (with $G = c = 1$) solve the TOV system; linearizing the autonomous form of the system about it gives a focus, and the resulting damped oscillation of $M(t_0)$ is what part 3 asserts.
4. **Radial stability**: the turning-point theorem planned with the maximum-mass statement identifies the branch $t_0 > t_0^\ast$ as unstable, matching the 1939 description of the second solution as "more condensed, and unstable".

Original versus derived numbers. The 1939 abstract states one solution below $\frac13 M_\odot$, two between $\frac13 M_\odot$ and $\frac34 M_\odot$, none above $\frac34 M_\odot$; the companion collapse paper of the same year quotes $0.7\,M_\odot$. The bounds above come from a direct numerical integration with the constants listed (fourth-order Runge–Kutta in $t$, unchanged to six digits when the step count is quadrupled); they sharpen the quoted fractions and show more than two solutions for masses near $M_\infty$. A coarse fit to this equation of state in the cited undergraduate treatment gives a larger maximum, about $0.8\,M_\odot$, which reflects the fit rather than the model.

Observational limit. Pulsar timing has measured neutron-star masses near and above $2\,M_\odot$, far above $M_{\mathrm{OV}}$, so neutron stars are not ideal neutron gases. The comparison excludes the matter model, not general relativity; interactions stiffen the matter, as the equation-of-state page explains.

## Sources

- J. R. Oppenheimer and G. M. Volkoff, "On Massive Neutron Cores", *Physical Review* 55 (1939), 374–381 (abstract: the sequence and the bounds $\frac13 M_\odot$ and $\frac34 M_\odot$). [doi:10.1103/PhysRev.55.374](https://doi.org/10.1103/PhysRev.55.374)
- R. C. Tolman, "Static Solutions of Einstein's Field Equations for Spheres of Fluid", *Physical Review* 55 (1939), 364–373 (the companion paper on the static field equations). [doi:10.1103/PhysRev.55.364](https://doi.org/10.1103/PhysRev.55.364)
- J. R. Oppenheimer and H. Snyder, "On Continued Gravitational Contraction", *Physical Review* 56 (1939), 455–459, first paragraph (the value $0.7\,M_\odot$). [doi:10.1103/PhysRev.56.455](https://doi.org/10.1103/PhysRev.56.455)
- R. R. Silbar and S. Reddy, "Neutron stars for undergraduates", *American Journal of Physics* 72 (2004), 892–905, arXiv:nucl-th/0309041v2, Section IV C (a fitted Fermi-gas sequence). [arXiv:nucl-th/0309041v2](https://arxiv.org/abs/nucl-th/0309041v2)
- J. Antoniadis et al., "A Massive Pulsar in a Compact Relativistic Binary", *Science* 340 (2013), 1233232, arXiv:1304.6875v1 ($2.01 \pm 0.04\,M_\odot$). [doi:10.1126/science.1233232](https://doi.org/10.1126/science.1233232)
- E. Fonseca et al., "Refined Mass and Geometric Measurements of the High-Mass PSR J0740+6620", *The Astrophysical Journal Letters* 915 (2021), L12, arXiv:2104.00880v2 ($2.08 \pm 0.07\,M_\odot$). [doi:10.3847/2041-8213/ac03b8](https://doi.org/10.3847/2041-8213/ac03b8)
