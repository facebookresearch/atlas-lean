# Oppenheimer–Volkoff sequence of ideal neutron cores

For a cold ideal neutron gas in general relativity, static spherical stars form a one-parameter family labeled by the central Fermi momentum, and each member has finite radius. The 1939 analysis reports no static solution above about three quarters of a solar mass.

This page is the ideal-neutron-gas instance only; general questions about relativistic stellar equilibrium for other equations of state are not stated here.

**Model assumption.** Use geometric units $G = c = 1$ and the energy density $\varepsilon(t)$ and pressure $p(t)$ of [the cold ideal neutron gas](ideal-neutron-gas-equation-of-state.md). For a central parameter $t_0 > 0$, a star is a pair $(m, t)$ of functions of the areal radius $r \in (0, R)$ satisfying the Tolman–Oppenheimer–Volkoff equations

$$
\frac{dm}{dr} = 4\pi r^2 \varepsilon(t), \qquad \frac{d\,p(t)}{dr} = -\frac{\big(\varepsilon(t) + p(t)\big)\big(m + 4\pi r^3 p(t)\big)}{r\,(r - 2m)},
$$

with $m(r) \to 0$ and $t(r) \to t_0$ as $r \to 0$, $r - 2m > 0$ and $t > 0$ on $(0, R)$, and $t(r) \to 0$ as $r \to R$. The radius is $R(t_0)$ and the gravitational mass is $M(t_0) = \lim_{r \to R} m(r)$.

**Theorem.** For every $t_0 > 0$ there is a unique continuously differentiable solution; its radius $R(t_0)$ is finite, and $2m(r)/r < 8/9$ for $0 < r < R(t_0)$.

## Depends on

- [Equation of state of a cold ideal neutron gas](ideal-neutron-gas-equation-of-state.md)

## Proof depends on

- [Equation of state of a cold ideal neutron gas](ideal-neutron-gas-equation-of-state.md)

## Expansion

The theorem follows from the cited review: its Appendix B, Eqs. (B25)–(B26), states that the completely degenerate Fermi gas, with $e_0 = mc^2$ in its Eq. (43), satisfies its conditions (i)–(iv) of Section II D. Its effective adiabatic index tends to $5/3$ at low density, so condition (iii) holds with any $\gamma_1 \in (4/3, 5/3)$. Its Theorem 2 then gives the unique regular local solution, Theorem 3 a finite radius, and Theorem 4 the bound $2m/r < 8/9$. A formalization checks that the parametric form on the equation-of-state page is that gas, using that page's parts 1, 3 and 4.
The shape of the family is what further pages state; each needs the following.

- **Low-density branch.** Continuous dependence of the solution and of its first zero of pressure on $t_0$, and the Newtonian, index-$3/2$ limit of $M$ and $R$ as $t_0 \to 0$.
- **Maximum mass.** Whether $M$ attains a unique global maximum, increases up to it, and which interval in solar masses encloses it. The 1939 abstract states that "for masses greater than $\frac34\odot$ there are no static equilibrium solutions"; the first paragraph of the companion collapse paper of the same year states that there are no static solutions "if the total mass of the neutrons is greater than $\sim 0.7\odot$"; the two passages differ. A page stating the maximum needs either the 1939 paper's computed value with a locator, or an interval-arithmetic enclosure of the solutions of the model above, integrated in the variable $t$ from a series start at the centre to the surface, fine enough to enclose $t_0^\ast$ and to certify $dM/dt_0 > 0$ below it.
- **Number of equilibria at each mass.** The 1939 abstract states that "for masses under $\frac13\odot$ only one equilibrium solution exists" and that for masses between $\frac13\odot$ and $\frac34\odot$ "two solutions exist, one stable and quasi-Newtonian, one more condensed, and unstable". These are qualitative bounds from an abstract, and the stability clause also needs the next item; a page stating the count needs the thresholds as certified values.
- **High-density branch and stability.** A mass curve by itself is not a stability criterion. Two pages are needed. One is the singular solution $m(r) = 3r/14$, $\varepsilon = 3/(56\pi r^2)$ of the system with $p = \varepsilon/3$, which the high-density limit approaches, and its linearization. The other is the radial pulsation equation as a Sturm–Liouville problem, with a dedicated source for the theorem relating changes of radial stability to critical points of $M(t_0)$.
- **The model itself.** A page stating the Tolman–Oppenheimer–Volkoff equations as the static, spherically symmetric reduction of the Einstein equation for a perfect fluid belongs with general stellar structure; once it exists, this node lists it under both dependency sections instead of assuming the equations.

Observational limit. Pulsar timing has measured neutron-star masses of $2.01 \pm 0.04$ and $2.08 \pm 0.07$ solar masses, far above the 1939 bound for this gas, so neutron stars are not ideal neutron gases. The comparison excludes the matter model, not general relativity; interactions stiffen the matter, as the equation-of-state page explains.

## Sources

- J. R. Oppenheimer and G. M. Volkoff, "On Massive Neutron Cores", *Physical Review* 55 (1939), 374–381, abstract ("For masses greater than $\frac34\odot$ there are no static equilibrium solutions"; readable on the [journal abstract page](https://journals.aps.org/pr/abstract/10.1103/PhysRev.55.374)). [doi:10.1103/PhysRev.55.374](https://doi.org/10.1103/PhysRev.55.374)
- J. R. Oppenheimer and H. Snyder, "On Continued Gravitational Contraction", *Physical Review* 56 (1939), 455–459, first paragraph. [doi:10.1103/PhysRev.56.455](https://doi.org/10.1103/PhysRev.56.455)
- E. Chavez Nambo and O. Sarbach, "Static spherical perfect fluid stars with finite radius in general relativity: a review", *Revista Mexicana de Física E* 18 (2021), 020208, arXiv:2010.02859v2, Section II D (conditions (i)–(iv) and Eq. (43)), Theorems 2–4, and Appendix B, Eqs. (B25)–(B26), in the numbering of that arXiv version. [arXiv:2010.02859v2](https://arxiv.org/abs/2010.02859v2)
- R. C. Tolman, "Static Solutions of Einstein's Field Equations for Spheres of Fluid", *Physical Review* 55 (1939), 364–373 (the companion paper on the static field equations). [doi:10.1103/PhysRev.55.364](https://doi.org/10.1103/PhysRev.55.364)
- J. Antoniadis et al., "A Massive Pulsar in a Compact Relativistic Binary", *Science* 340 (2013), 1233232, arXiv:1304.6875v1, abstract. [doi:10.1126/science.1233232](https://doi.org/10.1126/science.1233232)
- E. Fonseca et al., "Refined Mass and Geometric Measurements of the High-Mass PSR J0740+6620", *The Astrophysical Journal Letters* 915 (2021), L12, arXiv:2104.00880v2, abstract. [doi:10.3847/2041-8213/ac03b8](https://doi.org/10.3847/2041-8213/ac03b8)
