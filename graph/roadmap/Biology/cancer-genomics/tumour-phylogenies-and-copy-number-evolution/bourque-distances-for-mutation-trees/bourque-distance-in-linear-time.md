# Bourque distance in linear time

This page asks how fast the Bourque distance of two labeled trees can be computed.

For labeled trees $S$ and $T$, $B(S, T)$ denotes their Bourque distance, defined on the page [Bourque distance](bourque-distance.md). For a labeled tree $S$, $L(S)$ is its label set.

**Proposition.** The Bourque distance $B(S, T)$ of labeled trees $S$ and $T$ can be computed in $O(|L(S)| + |L(T)|)$ time.

## Depends on

- [Bourque distance](bourque-distance.md)

## Proof depends on

- [Bourque distance](bourque-distance.md)
- [Robinson–Foulds distance](../../../phylogenetics/splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/rf-dist.md)
- [Linear-time Robinson–Foulds comparison of two trees (Day)](../../../phylogenetics/splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/day-s-linear-time-robinson-foulds-algorithm.md)

## Sources

- K. Jahn, N. Beerenwinkel and L. Zhang, "The Bourque distances for mutation trees of cancers", Algorithms for Molecular Biology 16 (2021), section "Bourque distances", Proposition 6, <https://doi.org/10.1186/s13015-021-00188-3>, PMCID: PMC8193869.
