# Kardoš–Král'–Miškuf–Sereni exponential Kekulé count theorem for fullerenes

Every fullerene with $n$ vertices has at least $2^{(n-380)/61}$ perfect matchings (Kekulé structures), so the Kekulé count of fullerenes grows exponentially in the number of carbon atoms.

Use fullerenes $F$, their Kekulé structures (perfect matchings) and their number $\Phi(F)$ as in [Fullerene graph](../../../Combinatorics/polytopes-simplicial-complexes/fullerene-polytopes-and-flat-cone-metrics/fullerene-graph.md).

**Theorem.** For every fullerene $F$ with $n$ vertices,

$$\Phi(F)\ge2^{(n-380)/61}.$$

Moreover $\Phi(F)\ge1$ for every fullerene, so the bound carries information only for $n>380$.

## Context

Research-level graph theory motivated by chemistry. Kekulé counts measure resonance stabilization; earlier bounds for fullerenes were only linear in $n$. The result confirmed for fullerenes the exponential lower bound conjectured by Lovász and Plummer for all bridgeless cubic graphs, which was later proved in general by Esperet, Kardoš, King, Král' and Norine.

## Depends on

- [Fullerene graph](../../../Combinatorics/polytopes-simplicial-complexes/fullerene-polytopes-and-flat-cone-metrics/fullerene-graph.md)

## Proof depends on

- [Petersen's theorem on cubic graphs](../../../GraphTheory/matchings-and-flows/petersen-s-theorem/petersen-bridgeless-cubic-has-perfect-ma.md)
- [Tutte's perfect matching criterion via odd components of vertex deletions](../../../GraphTheory/matchings-and-flows/gallai-edmonds-structure-and-blossoms/tutte-perfect-matching-criterion.md)

## Expansion

Existence of one perfect matching is Petersen's theorem, a consequence of Tutte's criterion for $3$-connected (hence bridgeless) cubic graphs. For the exponential bound, use that fullerenes are cyclically $5$-edge-connected. Choose greedily a family of pairwise far-apart hexagons, about $(n-380)/61$ of them, each of whose neighbourhood can be modified independently; using a perfect matching of a suitable reduced graph (obtained from Tutte's criterion and edge-connectivity), each chosen hexagon can be made alternating, and rotating each alternating hexagon independently yields $2^{(n-380)/61}$ distinct perfect matchings. The constants $380$ and $61$ come from the size of the excluded neighbourhoods.

## Sources

- František Kardoš, Daniel Král', Jozef Miškuf and Jean-Sébastien Sereni, *Fullerene graphs have exponentially many perfect matchings*, Journal of Mathematical Chemistry 46 (2009), no. 2, 443–447. <https://doi.org/10.1007/s10910-008-9471-7>
