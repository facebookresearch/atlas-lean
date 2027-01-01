# Moran particle system with bounded mutation on a compact type space

Let $E$ be a compact metric space and $B$ a bounded jump-type mutation generator on $C(E)$, $B f(x) = \int (f(y) - f(x))\, \kappa(x, dy)$, given by a weakly continuous kernel $\kappa$ of total rate at most $\lambda$, as for a [bounded-rate jump Markov process](../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/bounded-rate-jump-markov-process-on-a-compact-sp.md). In the Moran system of $N$ particles with types in $E$, each particle mutates independently according to $\kappa$, and for each ordered pair $(i, j)$ of distinct particles, at rate $1/2$, particle $j$ is replaced by a copy of particle $i$. Then:

- the $N$-particle system is a bounded-rate jump process on $E^N$, obtained from the summed kernel of the mutation and resampling jumps;
- its empirical measure $\frac1N \sum_{i=1}^N \delta_{x_i}$ is a càdlàg Markov process on $\mathcal M_1(E)$, with generator $A_N$ acting on the polynomial test functions $\Phi_f(\mu) = \langle f, \mu^{\otimes n} \rangle$, $f \in C(E^n)$.

For finite $E$ the system is a finite-state continuous-time Markov chain. Unbounded Feller mutation, such as Brownian mutation on a circle, is a separate target.

## Depends on

- [Bounded-rate jump Markov process on a compact space by uniformization](../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/bounded-rate-jump-markov-process-on-a-compact-sp.md)
- [Empirical measure of a sample](../../../../Probability/large-deviations/sanov-s-theorem/sample-empirical-measure.md)
- [Probability measures on a separable space form a metrizable space](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-separable-space-are-metrizable.md)
- [Path of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)

## Proof depends on

- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md)
- [Continuity on a compact uniform space implies uniform continuity](../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [The Borel σ-algebra of the space of probability measures](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/borel-sigma-algebra-of-the-space-of-probability-measures.md)
- [Thinning](../../../../Probability/point-processes/poisson-processes/thinning-2.md)
- [Empirical frequency of a set](../../../../Probability/large-deviations/sanov-s-theorem/sample-empirical-measure-apply.md)
- [The continuous image of a compact space is compact](../../../../Topology/compactness/compact-image.md)
- [A compact subset of a Hausdorff space is closed](../../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md)
- [A continuous surjection from a compact space to a Hausdorff space is quotient](../../../../Topology/compactness/maps-from-compact-to-hausdorff/quotient-map.md)
- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)
- [Finite interacting particle systems (graphical construction)](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/poisson-construction-of-finite-interacting-particle-systems.md)
- [Strong lumpability onto the image of a finite Markov chain](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/strong-lumpability-of-finite-markov-chains.md)

## Expansion

- Dynkin’s lumpability criterion for bounded-rate jump processes on compact metric spaces under continuous maps for which the pushforward jump kernel is constant on each fibre.

## Sources

- D. A. Dawson, "Measure-valued Markov processes", in *École d'Été de Probabilités de Saint-Flour XXI–1991*, Lecture Notes in Mathematics 1541, Springer, 1993, Moran approximation, <https://link.springer.com/chapter/10.1007/BFb0084190>
