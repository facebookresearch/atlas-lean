# k-Bourque distance

This page defines a family of distances between labeled trees that matches the nodes of the two trees and compares their local neighbourhoods with the Bourque distance.

For labeled trees $S$ and $T$, $B(S, T)$ denotes their Bourque distance, defined on the page [Bourque distance](bourque-distance.md). For a labeled tree $T$, a node $u$ and an integer $k > 0$, the **$k$-star subtree** $C_k(u)$ is the subtree of $T$ induced by the nodes $v$ with $d(u, v) \le k$; $E(C_k(u))$ is its set of edges.

For labeled trees $S$ and $T$ with $n$ and $n'$ nodes, $n \le n'$, let $BG_k(S, T)$ be the complete weighted bipartite graph with parts $\{\emptyset_1, \dots, \emptyset_{n' - n}\} \cup V(S)$ and $V(T)$, where each $\emptyset_i$ is a copy of the empty graph. The edge $(x, y)$ with $x \in V(S)$ and $y \in V(T)$ has weight $B(C_k(x), C_k(y))$, and the edge $(\emptyset_i, y)$ has weight $|E(C_k(y))|$.

**Definition.** For $k \ge 1$, the **$k$-Bourque distance** $B_k(S, T)$ is the minimum weight of a perfect matching in $BG_k(S, T)$.

## Depends on

- [Bourque distance](bourque-distance.md)

## Proof depends on

None; this is a definition.

## Remarks

**The source's claims beyond the statement above.** Like the Robinson–Foulds distance, the Bourque distance tends to overpenalize certain labeling differences and can saturate quickly; the $k$-Bourque distances take more values than the basic version. (Jahn, Beerenwinkel and Zhang 2021, section "High-order Bourque distances for labelled trees")

## Sources

- K. Jahn, N. Beerenwinkel and L. Zhang, "The Bourque distances for mutation trees of cancers", Algorithms for Molecular Biology 16 (2021), section "High-order Bourque distances for labelled trees", Definition 3, <https://doi.org/10.1186/s13015-021-00188-3>, PMCID: PMC8193869.
