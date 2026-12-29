# Properties of k-Bourque distances

This page asks what the $k$-Bourque distances reduce to for large $k$, and which axioms of a metric they satisfy.

For labeled trees $S$ and $T$, $B(S, T)$ is their [Bourque distance](bourque-distance.md) and $B_k(S, T)$, for $k \ge 1$, their [k-Bourque distance](k-bourque-distance.md). A labeled tree is **1-labeled** if every node carries exactly one label, and $\mathrm{diam}(X)$ is the diameter of a tree $X$.

**Proposition.**

1. For 1-labeled trees $S$ and $T$ with $|V(S)| = |V(T)| = n$, $B_k(S, T) = n \cdot B(S, T)$ for every $k \ge \max(\mathrm{diam}(S), \mathrm{diam}(T))$.
2. For each $k \ge 1$, $B_k$ is non-negative and symmetric and satisfies the triangle inequality. It is a pseudometric: a single node labelled $\{a, b\}$ and a single node labelled $\{a\}$ are distinct labeled trees at distance $0$.

## Depends on

- [k-Bourque distance](k-bourque-distance.md)
- [Bourque distance](bourque-distance.md)

## Proof depends on

The proof is in the source's Additional file 1; dependencies not recorded.

## Sources

- K. Jahn, N. Beerenwinkel and L. Zhang, "The Bourque distances for mutation trees of cancers", Algorithms for Molecular Biology 16 (2021), section "High-order Bourque distances for labelled trees", Proposition 7, <https://doi.org/10.1186/s13015-021-00188-3>, PMCID: PMC8193869.
