# Kardoš–Král'–Miškuf–Sereni exponential Kekulé count theorem for fullerenes

Every fullerene with $n$ vertices has at least $2^{(n-380)/61}$ perfect matchings (Kekulé structures), so the Kekulé count of fullerenes grows exponentially in the number of carbon atoms.

Use fullerenes $F$, their Kekulé structures (perfect matchings) and their number $\Phi(F)$ as in [Fullerene graph](../../../Combinatorics/polytopes-simplicial-complexes/fullerene-polytopes-and-flat-cone-metrics/fullerene-graph.md).

**Theorem.** For every fullerene $F$ with $n$ vertices,

$$\Phi(F)\ge2^{(n-380)/61}.$$

Moreover $\Phi(F)\ge1$ for every fullerene, so the bound carries information only for $n>380$.

## Context

Research-level graph theory motivated by chemistry. Kekulé counts measure resonance stabilization; earlier bounds for fullerenes were only linear in $n$. The result confirmed for fullerenes an exponential lower bound that Lovász and Plummer had conjectured for all bridgeless cubic graphs; Esperet, Kardoš, King, Král' and Norine later proved that conjecture in general, showing that every bridgeless cubic graph $G$ has at least $2^{\lvert V(G)\rvert/3656}$ perfect matchings.

## Depends on

- [Fullerene graph](../../../Combinatorics/polytopes-simplicial-complexes/fullerene-polytopes-and-flat-cone-metrics/fullerene-graph.md)

## Proof depends on

- [Petersen's theorem on cubic graphs](../../../GraphTheory/matchings-and-flows/petersen-s-theorem/petersen-bridgeless-cubic-has-perfect-ma.md)
- [Tutte's perfect matching criterion via odd components of vertex deletions](../../../GraphTheory/matchings-and-flows/maximum-matchings-blossoms-and-gallai-edmonds/gallai-edmonds-structure-and-blossoms/tutte-perfect-matching-criterion.md)

## Expansion

Existence of one perfect matching is Petersen's theorem, a consequence of Tutte's criterion for $3$-connected (hence bridgeless) cubic graphs. For the exponential bound, use that fullerenes are cyclically $5$-edge-connected. Choose greedily a family of pairwise far-apart hexagons, at least $(n-380)/61$ of them, each of whose neighbourhood can be modified independently; using a perfect matching of a suitable reduced graph (obtained from Tutte's criterion and edge-connectivity), each chosen hexagon can be made alternating, and rotating each alternating hexagon independently yields at least $2^{(n-380)/61}$ distinct perfect matchings. The constants $380$ and $61$ come from the size of the excluded neighbourhoods.

## Sources

- František Kardoš, Daniel Král', Jozef Miškuf and Jean-Sébastien Sereni, *Fullerene graphs have exponentially many perfect matchings*, Journal of Mathematical Chemistry 46 (2009), no. 2, 443–447. <https://doi.org/10.1007/s10910-008-9471-7>
- Louis Esperet, František Kardoš, Andrew D. King, Daniel Král' and Serguei Norine, *Exponentially many perfect matchings in cubic graphs*, Advances in Mathematics 227 (2011), no. 4, 1646–1664 (the abstract states that the bound $2^{\lvert V(G)\rvert/3656}$ confirms an old conjecture of Lovász and Plummer). <https://doi.org/10.1016/j.aim.2011.03.015>
