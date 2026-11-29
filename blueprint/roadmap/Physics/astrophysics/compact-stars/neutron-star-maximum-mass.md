# Maximum mass of cold neutron stars in general relativity

Planned target: within a stated class of cold equations of state, the gravitational masses of static, spherically symmetric stars should be bounded above. Existence of finite-radius stars is established for a precise class; the mass bound, whether it is attained, and radial stability are held as separate acceptance tasks.

**Model.** A static, spherically symmetric, cold perfect-fluid star in general relativity obeys the Tolman–Oppenheimer–Volkoff equations

$$
\frac{dP}{dr} = -\frac{G\big(\varepsilon + P\big)\big(m c^2 + 4\pi r^3P\big)}{c^4\,r^2\big(1 - 2Gm/(rc^2)\big)}, \qquad \frac{dm}{dr} = \frac{4\pi r^2\varepsilon}{c^2},
$$

with $m(0) = 0$, central pressure $P(0) = p_c > 0$, energy density $\varepsilon$ and pressure $P$. For each central particle density $n_c>0$, set $p_c=p(n_c)$; the central pressure therefore lies in the range of the equation of state. The surface radius $R$ is the first zero of $P$, and the gravitational mass is $M=m(R)$.

**Equation-of-state class $\mathcal E$.** The pressure is a continuously differentiable function $p(n)$ of the particle density $n \ge 0$ with (i) $p(n) > 0$ for $n > 0$; (ii) $p$ increasing; (iii) a constant $\gamma_1 > 4/3$ with $\gamma(n) = n\,p'(n)/p(n) \ge \gamma_1$ for all small enough $n > 0$; (iv) rest-mass energy per particle $e_0 > 0$. The energy density is $\varepsilon(n) = n e_0 + n\int_0^n p(\nu)\,\nu^{-2}\,d\nu$ (isentropic fluid), and $P$ and $\varepsilon$ are related through $n$.

**Statement.**

1. *(Established.)* For $p \in \mathcal E$ and each admissible $p_c=p(n_c)$ with $n_c>0$, there is a unique continuously differentiable regular solution; it has finite radius $R(p_c)$, and $2Gm(r)/(rc^2) < 8/9$ for $0 < r < R(p_c)$. This defines the mass function $p_c \mapsto M(p_c)$.
2. *(Mass bound, deferred.)* Specify the low-density equation of state below a matching density $\varepsilon_0$, the causal class allowed above it, and the admissible central pressures. Determine which supremum of $M$ is bounded and with what constant under those assumptions.
3. *(Attainment, deferred.)* Determine whether that supremum is attained at a finite central pressure; a finite bound alone is not a maximum.
4. *(Radial stability, deferred.)* Identify conditions, if any, relating a change in the number of unstable radial modes to a turning point along a specified equilibrium family.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1 is the main result of the cited review: local existence and uniqueness at a regular centre is its Theorem 2; Theorem 3 excludes an infinite radius when $\gamma_1 > 4/3$; and Theorem 4 gives $2m/r < 8/9$, which excludes the denominator vanishing before the surface. The low-density condition is $\gamma_1 > 4/3$, that is, polytropic index below $3$ near the surface. The Newtonian finite-radius criterion for polytropes, index below $5$, is not what that source proves in general relativity, and this page does not claim it.

Parts 2 to 4 are held. Each is a future acceptance task, and none is implied by part 1.

- **Mass bound (part 2).** Missing: a readable source stating the bound as a theorem, with its exact hypotheses (the equation of state below $\varepsilon_0$, causality and stability conditions above it) and the form of the bound. The cited 1974 paper reports $3.2$ solar masses from general relativity, causality and Le Chatelier's principle for its own choice of low-density equation of state and matching density. That is one restricted bound, not a general theorem with an explicit constant, and a scaling law in $\varepsilon_0$ is not asserted here until a source with a locator is read.
- **Attained maximum (part 3).** A finite supremum need not be attained. Missing: continuity of $M$ in $p_c$ on $(0, \infty)$, its limits as $p_c \to 0$ and as $p_c \to \infty$, and the hypotheses under which they hold.
- **Radial stability (part 4).** Missing: the radial pulsation equation as a Sturm–Liouville problem, with its boundary conditions, and a dedicated source stating the turning-point theorem with its hypotheses and a locator. Until then, no stability claim is made for any branch of $M(p_c)$.
- **The TOV equation as a page of its own**, the static spherically symmetric reduction of the Einstein equation with a perfect fluid, which this node will then list under its dependency sections.

The Chandrasekhar mass of an ideal white dwarf is the Newtonian, electron-supported analogue of the question, recorded here as context rather than as a dependency. The numerical maximum mass of real neutron stars depends on the equation of state of dense matter, which is not settled; the cited lecture notes give a probable range of 2 to 3 solar masses.

## Sources

- E. Chavez Nambo and O. Sarbach, "Static spherical perfect fluid stars with finite radius in general relativity: a review", *Revista Mexicana de Física E* 18 (2021), 020208, arXiv:2010.02859v2, Section II D (conditions (i)–(iv)), Theorem 2, Theorem 3 and Theorem 4. [arXiv:2010.02859v2](https://arxiv.org/abs/2010.02859v2)
- J. R. Oppenheimer and G. M. Volkoff, "On Massive Neutron Cores", *Physical Review* 55 (1939), 374–381. [doi:10.1103/PhysRev.55.374](https://doi.org/10.1103/PhysRev.55.374)
- C. E. Rhoades and R. Ruffini, "Maximum Mass of a Neutron Star", *Physical Review Letters* 32 (1974), 324–327 (abstract: $3.2$ solar masses under the paper's assumptions). [doi:10.1103/PhysRevLett.32.324](https://doi.org/10.1103/PhysRevLett.32.324)
- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 12–13](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter12-13.pdf), Section 13.2: the maximum neutron-star mass is uncertain but probably 2–3 solar masses.
