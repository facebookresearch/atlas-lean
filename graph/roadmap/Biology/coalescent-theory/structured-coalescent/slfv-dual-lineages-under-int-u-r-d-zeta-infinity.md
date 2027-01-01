# Spatial Λ-Fleming–Viot lineages exist when ∫ u r^d ζ is finite

In the setting of the [lineages of the spatial Λ-Fleming–Viot model](slfv-dual-lineages-bounded-radius-and-finite-eve.md), drop the bounds on the radius and on the mass of $\zeta$, and assume only

$$\Lambda_1 = \int u\, V_d r^d\, \zeta(dr, du) < \infty ,$$

the $d$-dimensional form of Barton, Etheridge and Véber's Assumption 2.4. The measure $\zeta$ may then have infinite mass near $u = 0$. Each block is affected by events at rate
$\Lambda_1$, so with $k \le n$ blocks the rate of events affecting at least one block is at most $k\Lambda_1$. The $n$-lineage process is therefore well defined as [a kernel on a
Poisson clock](../../../Probability/markov-chains/construction-of-markov-chains/poissonized-markov-chain-semigroup.md) of rate $n\Lambda_1$. In each step the kernel picks a label $i \in \{1, \dots, n\}$ uniformly and stays put unless $i$ is the least label of its block; otherwise it draws $(r, u)$ proportional to
$u\, V_d r^d\, \zeta$ and a center $x$ uniform in the ball of radius $r$ around $i$'s block, declares $i$'s block affected, lets each other block in $B(x, r)$ be affected with
probability $u$, and keeps the event only if $i$'s block is the lowest-labelled affected block. Under this kernel, the rate of an event affecting exactly a given set $A$ of blocks
equals its rate under the Poisson event description: it is generated only through the least label $i$ of $A$, which is selected at rate $\Lambda_1$, so events with radius in $dr$,
impact in $du$ and center in $dx$ covering $i$'s block arrive at rate $u\, \zeta(dr, du)\, dx$, the Poisson rate times the probability $u$ that $i$'s block is affected, and the other blocks are
then affected independently with probability $u$ as in the Poisson description. With bounded radius and finite $\zeta$ it is the process
of the bounded case. If $\Lambda_1 = 0$ the process is constant. The process is a Poisson-clocked state-dependent Markov process, not an additive compound Poisson
process, when $n \ge 2$.

## Depends on

- [Lineages of the spatial Λ-Fleming–Viot model with bounded event radius](slfv-dual-lineages-bounded-radius-and-finite-eve.md)
- [Poisson random measure with σ-finite intensity](../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)
- [Markov kernels](../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md)
- [Semigroup and generator of a Markov chain on a Poisson clock](../../../Probability/markov-chains/construction-of-markov-chains/poissonized-markov-chain-semigroup.md)

## Proof depends on

- [Integration against a measure with a density](../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Mass under reweighting of an s-finite kernel](../../../Probability/kernels/a-kernel-weighted-by-a-density/mass-under-reweighting-of-an-s-finite-kernel.md)
- [The section formula for a joint transition](../../../Probability/kernels/joint-kernels-from-sequential-transitions/the-section-formula-for-a-joint-transition.md)
- [Markov chain construction on a standard Borel space](../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-construction.md)
- [Independent thinning of a Poisson process](../../../Probability/point-processes/poisson-processes/thinning-2.md)

## Expansion

- Measurability of the least-label transition on spatially labelled partitions, including states where distinct blocks share a location.
- Equality of the joint rate measures of the center, radius, impact and parent location under the least-label rule and the Poisson event model for each nonempty set of affected blocks.
- The Markov property for Poisson-clocked chains with self-transitions on a Polish space, and equality in law at different clock rates when the initial laws and off-diagonal jump kernels agree.

## Sources

- N. H. Barton, A. M. Etheridge and A. Véber, "A new model for evolution in a spatial continuum", arXiv:0904.0210 (2010), Assumption 2.4 (condition (5)) and the discussion after it (stated there for $d = 2$).
