# Pechukas–Pollak Periodic-Orbit Dividing Surface Theorem

In a two-degree-of-freedom collinear reaction, an unstable periodic orbit stretching across the reaction channel between two equipotential arcs defines a dividing line; when it is the only such orbit at a given energy, no trajectory recrosses it and classical transition-state theory on it is exact.

Let $H(q,p)=\tfrac12|p|^2+V(q)$ on $\mathbb{R}^2\times\mathbb{R}^2$ in mass-weighted (skewed) coordinates for a collinear reaction, with $V\in C^2(\mathbb{R}^2)$. Fix an energy $E$ and suppose that, inside an interaction region $K$, the classically allowed set $\{q\in K:V(q)\le E\}$ is a topological strip bounded by two disjoint arcs of the equipotential $\{V=E\}$, whose two open ends lead into the reactant and product channels, and that $\nabla V\ne 0$ on these arcs. A periodic orbit dividing surface (PODS) at energy $E$ is a periodic solution of energy $E$ whose configuration-space projection $\Gamma$ is a simple curve joining the two arcs, traversed back and forth between turning points on them where $p=0$; such a curve separates the strip into a reactant side and a product side. The associated phase-space dividing surface is $D_\Gamma=\{(q,p):q\in\Gamma,\ H(q,p)=E\}$, and its transition-state flux is $N_{\Gamma}(E)$, $h$ times the microcanonical flux of forward crossings of $\Gamma$ (in the normalization of the sum of states). Let $N(E)$ be $h$ times the microcanonical flux of reactive trajectories at energy $E$, each counted once.

Theorem. Under these assumptions:

1. (Trapped trajectories, 1977.) If along a continuous one-parameter family of initial conditions at energy $E$ the asymptotic outcome changes from reactive to nonreactive, then the boundary initial condition generates a trajectory that remains in the interaction region for all positive times; its omega-limit set is a nonempty compact invariant subset of the energy shell over the strip (in chaotic scattering it need not be a periodic orbit).
2. (Upper bound.) For every PODS $\Gamma$ at energy $E$, $N(E)\le N_{\Gamma}(E)$.
3. (Exactness, 1978.) If at energy $E$ the strip contains exactly one PODS $\Gamma_E$ and $\Gamma_E$ is unstable (hyperbolic), then no trajectory of energy $E$ crosses $\Gamma_E$ more than once, and $N(E)=N_{\Gamma_E}(E)$; that is, classical transition-state theory on $D_{\Gamma_E}$ is exact at that energy. In particular this holds at every energy of an interval above the reaction threshold on which the PODS is unique.

## Context

The PODS theorem gave the first dynamical characterization of the transition state as an invariant object rather than a saddle point of the potential, explaining when conventional transition-state theory is exact and how its failure is tied to multiple periodic orbits and trapped trajectories.

## Depends on

None.

## Proof depends on

- [Garrett–Truhlar Variational Transition-State Rate Hierarchy](variational-tst-rate-hierarchy.md)

## Expansion

Item 1 is a continuity argument: the time to leave the interaction region is unbounded near a change of outcome, so the boundary trajectory stays in the compact strip forever, and its omega-limit set is a nonempty compact invariant set. Item 2 is the general transition-state bound of the variational hierarchy, since every reactive trajectory crosses $\Gamma$ forward at least once. For item 3, Pollak and Pechukas (1978) analyze trajectories crossing a unique hyperbolic PODS $\Gamma_E$ more than once via a continuity family between crossing segments, showing that a recrossing trajectory forces a second distinct PODS stretching across the strip, contradicting uniqueness. Hence every crossing is a single forward reactive crossing and the fluxes coincide. Prerequisites are the topology of the allowed strip and Jacobi-metric geodesic arguments for orbits bouncing between equipotentials, continuity of exit times and outcomes with respect to initial data, omega-limit sets of bounded trajectories in a two-degree-of-freedom energy shell, and the existence lemma producing a second periodic orbit dividing surface from a recrossing trajectory of a unique hyperbolic one (a minimax argument for orbits between the bounding equipotentials); no identification of general invariant sets with periodic orbits is used.

## Sources

- P. Pechukas and E. Pollak, Trapped trajectories at the boundary of reactivity bands in molecular collisions, J. Chem. Phys. 67 (1977) 5976–5977. [doi:10.1063/1.434777](https://doi.org/10.1063/1.434777)
- E. Pollak and P. Pechukas, Transition states, trapped trajectories, and classical bound states embedded in the continuum, J. Chem. Phys. 69 (1978) 1218–1226. [doi:10.1063/1.436658](https://doi.org/10.1063/1.436658)
