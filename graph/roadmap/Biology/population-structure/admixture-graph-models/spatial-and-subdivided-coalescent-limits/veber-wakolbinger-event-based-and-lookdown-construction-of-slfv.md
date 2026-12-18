# Veber and Wakolbinger's event-based construction and lookdown representation of the spatial Lambda-Fleming-Viot process

The spatial $\Lambda$-Fleming-Viot process can be built directly from a Poisson point process of reproduction events, and it has a lookdown representation whose empirical measures converge to it.

Let $d \ge 1$, let $u \in (0,1]$ and let $\mu(dr)$ be a $\sigma$-finite measure on $(0,\infty)$ with $\int_0^\infty r^d\,\mu(dr) \lt \infty$. Let $\Pi$ be a Poisson point process on $\mathbb R \times \mathbb R^d \times (0,\infty)$ with intensity $dt \otimes dx \otimes \mu(dr)$; at an event $(t, x, r)$, a fraction $u$ of the population in the ball $B(x,r)$ is replaced by offspring of a parent chosen uniformly from the ball, with its type.

**Theorem (Véber and Wakolbinger, 2015).** There is a lookdown particle system with spatial positions and levels, driven by $\Pi$, whose empirical measures $\Xi_t$ on space times types are almost surely well defined for all $t$ and satisfy

$$
\Xi^{(\ell)}_t \to \Xi_t \quad \text{as } \ell \to \infty \text{ almost surely},
$$

where $\Xi^{(\ell)}_t$ uses the first $\ell$ levels. The limit solves the martingale problem of the spatial $\Lambda$-Fleming-Viot process, which yields an event-based construction of this process without duality, and the genealogy read from the levels is the spatial $\Lambda$-coalescent.

## Depends on

- [Spatial Λ-Fleming–Viot lineages exist when ∫ u r^d ζ is finite](../../../coalescent-theory/structured-coalescent/slfv-dual-lineages-under-int-u-r-d-zeta-infinity.md)
- [Infinite lookdown, de Finetti limit and the Λ-Fleming–Viot process](../../../coalescent-theory/coalescents/infinite-lookdown-de-finetti-limit-and-lambda-fl.md)

## Proof depends on

- [Poisson random measure with σ-finite intensity](../../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)
- [Lineages of the spatial Λ-Fleming–Viot model with bounded event radius](../../../coalescent-theory/structured-coalescent/slfv-dual-lineages-bounded-radius-and-finite-eve.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The spatial $\Lambda$-Fleming-Viot process, its reproduction events and the integrability condition on the radius measure.
2. Construction of the lookdown particle system with spatial labels and levels and proof of exchangeability given positions.
3. Convergence of empirical measures, the martingale-problem characterisation and identification of the genealogy.

## Sources

- [Véber and Wakolbinger, *The spatial Lambda-Fleming–Viot process: An event-based construction and a lookdown representation*, Annales de l'Institut Henri Poincaré, Probabilités et Statistiques (2015)](https://doi.org/10.1214/13-AIHP571)
