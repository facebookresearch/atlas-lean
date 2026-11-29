# Maximum mass of cold neutron stars in general relativity

In general relativity a cold star of any causal equation of state has a maximum mass: along the sequence of hydrostatic models parameterized by central density the mass rises to a maximum and then falls, and models past the maximum are unstable.

Let a static, spherically symmetric, cold star obey the Tolman–Oppenheimer–Volkoff equation

$$
\frac{dP}{dr} = -\frac{G\big(\varepsilon + P\big)\big(m c^2 + 4\pi r^3P\big)}{c^4\,r^2\big(1 - 2Gm/(rc^2)\big)}, \qquad \frac{dm}{dr} = \frac{4\pi r^2\varepsilon}{c^2},
$$

with a barotropic equation of state $P = P(\varepsilon)$, where $\varepsilon$ is the energy density, $P$ is continuous and nondecreasing, and $0 \le dP/d\varepsilon \le 1$ (causality). For central energy density $\varepsilon_c$ let $M(\varepsilon_c)$ be the gravitational mass at the first zero of $P$.

**Statement.**

1. If the low-density part of the equation of state behaves like a polytrope of index below $5$, then for each $\varepsilon_c > 0$ there is a unique regular solution with finite radius $R(\varepsilon_c)$, and $2GM/(Rc^2) < 1$.
2. $M(\varepsilon_c)$ is bounded on $(0, \infty)$; for an equation of state that is known up to a density $\varepsilon_0$ and only causal above it, $\sup M \le C\,\varepsilon_0^{-1/2}$ with an explicit constant $C$ (Rhoades–Ruffini type bound).
3. At a maximum of $M(\varepsilon_c)$ the fundamental radial pulsation mode changes stability (turning-point criterion): models with $dM/d\varepsilon_c < 0$ just beyond the first maximum are unstable.

The numerical maximum depends on the equation of state of dense matter, which is a research question; the cited lecture notes give a probable range of 2 to 3 solar masses.

## Depends on

- [Chandrasekhar mass of an ideal white dwarf](chandrasekhar-mass.md)

## Proof depends on

None.

## Expansion

This research-level node needs, as pages of their own:

1. **The TOV equation** as the static spherically symmetric limit of Einstein's equations with a perfect fluid (the Newtonian limit recovers the hydrostatic equilibrium of the [Lane–Emden equation](../stellar-structure/lane-emden-equation.md)).
2. **Existence, uniqueness and finite radius** for each central density, for equations of state with $P(\varepsilon) \to 0$ fast enough at low density.
3. **Buchdahl's inequality** $R > \frac98\cdot\frac{2GM}{c^2}$ for nonincreasing energy density, which bounds compactness.
4. **The causal mass bound**: maximizing $M$ over equations of state that are causal above $\varepsilon_0$ by a variational argument.
5. **Radial stability**: the Sturm–Liouville problem for radial perturbations and the turning-point theorem relating sign changes of the lowest eigenvalue to extrema of $M(\varepsilon_c)$.

The dependency on the Chandrasekhar page records the Newtonian ultra-relativistic limit, in which the mass is independent of density and the turning point degenerates.

## Sources

- J. R. Oppenheimer and G. M. Volkoff, *On massive neutron cores*, Physical Review 55(4), 374–381 (1939), [doi:10.1103/PhysRev.55.374](https://doi.org/10.1103/PhysRev.55.374).
- C. E. Rhoades and R. Ruffini, *Maximum mass of a neutron star*, Physical Review Letters 32(6), 324–327 (1974), [doi:10.1103/PhysRevLett.32.324](https://doi.org/10.1103/PhysRevLett.32.324).
- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 12–13](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter12-13.pdf), Section 13.2: the maximum neutron-star mass is uncertain but probably 2–3 solar masses.
