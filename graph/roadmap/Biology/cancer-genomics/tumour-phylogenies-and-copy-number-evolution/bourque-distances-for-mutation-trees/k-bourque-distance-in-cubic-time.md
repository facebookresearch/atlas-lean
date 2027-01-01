# k-Bourque distance in cubic time

This page asks how fast a $k$-Bourque distance of two labeled trees can be computed.

For labeled trees $S$ and $T$ and $k \ge 1$, $B_k(S, T)$ is their [k-Bourque distance](k-bourque-distance.md).

**Proposition.** Let $S$ and $T$ be labeled trees with $n$ and $n'$ nodes, and let $k \ge 1$. If the Bourque distance between any two $k$-star subtrees $C_k(x)$ of $S$ and $C_k(y)$ of $T$ can be computed in $O(\max(n, n'))$ time, then $B_k(S, T)$ can be computed in $O(\max(n, n')^3)$ time.

## Depends on

- [k-Bourque distance](k-bourque-distance.md)

## Proof depends on

- [k-Bourque distance](k-bourque-distance.md)
- [The Hungarian method in O(n^3) word-RAM time](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/flow-decompositions-separators-and-chain-covers/hungarian-method-word-ram.md)

## Remarks

**The source's claims beyond the statement above.** The source's remark after Proposition 7 states the $O(\max(n, n')^3)$ bound with each Bourque distance between $k$-star subtrees taking $O(\max(n, n'))$ time in the worst case, and the minimum-weight perfect matching taking $O(\max(n, n')^3)$ time.

## Sources

- K. Jahn, N. Beerenwinkel and L. Zhang, "The Bourque distances for mutation trees of cancers", Algorithms for Molecular Biology 16 (2021), section "High-order Bourque distances for labelled trees", Remark after Proposition 7, <https://doi.org/10.1186/s13015-021-00188-3>, PMCID: PMC8193869.
