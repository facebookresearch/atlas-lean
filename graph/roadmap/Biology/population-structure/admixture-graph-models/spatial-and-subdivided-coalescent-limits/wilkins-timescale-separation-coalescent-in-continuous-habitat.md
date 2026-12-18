# Wilkins's separation-of-timescales approximation for the coalescent in a two-dimensional continuous population

In a two-dimensional rectangular habitat, the pairwise coalescence time splits into a scattering phase on the crossing time scale, depending on sampling locations, and a collecting phase that is exponential with a long-term effective size.

Consider a population of uniform density $\rho \gt 0$ in a rectangle with reflecting boundaries, of area $A$ and fixed aspect ratio (sides $a\sqrt A$ and $\sqrt A/a$ for a fixed $a \gt 0$), with Gaussian dispersal of variance $\sigma^2$ per coordinate per generation, and two genes sampled at locations $x$ and $y$ given in coordinates relative to the rectangle; let $T$ be their coalescence time. With the shape fixed, a lineage needs a time of order $\tau_A = A/\sigma^2$ generations to cross the habitat; for elongated rectangles the long-axis crossing time is larger. Assume the separation-of-timescales regime in which the population size $\rho A$ is much larger than $\tau_A$, that is, $\rho\sigma^2 \gg 1$.

**Theorem (Wilkins, 2004; separation-of-timescales approximation).** For $t$ much larger than $\tau_A$,

$$
P(T \gt t) \approx \bigl(1 - F_A(x,y)\bigr)\,e^{-t/N_e(A)},
$$

where $F_A(x,y)$ is the probability of coalescence during the scattering phase, computed from the Green's function of the separation process in the rectangle and depending on the positions of $x$ and $y$ relative to the boundaries, and $N_e(A) \ge \rho A$ is a long-term effective size depending on $\rho$, $\sigma^2$ and the shape of the habitat. The genealogy of a sample is then approximately Kingman's coalescent run at rate $1/N_e(A)$ after the scattering phase. The two clocks differ: scattering takes of order $A/\sigma^2$ generations, collecting of order $N_e(A)$; when $\rho A$ is not large compared with $A/\sigma^2$ deep branches are longer than under the neutral coalescent, and if $A \to \infty$ with fixed shape and $\rho\sigma^2$ fixed, comparison with the large-torus lattice results (not part of this approximation) suggests a collecting time of order $A\log A$.

## Depends on

- [Isolation by distance](../../../coalescent-theory/structured-coalescent/isolation-by-distance.md)
- [Scattering and collecting phases of the many-demes coalescent](../../../coalescent-theory/structured-coalescent/many-demes-scattering-collecting-phases.md)

## Proof depends on

- [Trotter's theorem on joint continuity of Brownian local time](../../../../Probability/stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/trotter-jointly-continuous-brownian-local-time.md)
- [Genealogies of samples from a large torus](../../../coalescent-theory/structured-coalescent/large-space-genealogical-limits.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The continuous-habitat model, the separation process of two lineages and its Green's function in a rectangle with reflecting boundaries.
2. The scattering phase: coalescence probability before the lineages become uniformly distributed, as a function of the sampling locations.
3. The collecting phase: approximately exponential coalescence at rate $1/N_e(A)$ with $N_e(A)$ explicit in the habitat geometry, and the regimes where the separation of timescales fails.

## Sources

- [Wilkins, *A Separation-of-Timescales Approach to the Coalescent in a Continuous Population*, Genetics (2004)](https://doi.org/10.1534/genetics.103.022830)
