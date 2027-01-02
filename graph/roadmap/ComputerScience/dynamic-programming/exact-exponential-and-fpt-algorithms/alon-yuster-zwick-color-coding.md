# Alon–Yuster–Zwick color-coding theorem: fixed-parameter tractable $k$-path and bounded-treewidth subgraphs

Finding a simple path on $k$ vertices in an $n$-vertex, $m$-edge graph is fixed-parameter tractable in single-exponential time $2^{O(k)} m \log n$ (and detecting any $k$-vertex pattern subgraph of treewidth $t$ takes time $2^{O(k)} n^{t+1}$ randomized and $2^{O(k)} n^{t+1} \log n$ deterministic), introducing the method of color-coding.

**Theorem (Alon, Yuster, and Zwick, 1995).** Let $G = (V, E)$ be a directed or undirected graph with $n$ vertices and $m$ edges, given by $n$, $m$ and a list of the edges, and let $k \ge 1$ be an integer. The case $k = 1$ and graphs without edges are treated separately in constant time, and in the bounds on time and on the size of hash families $m$ and $\log n$ are read as at least $1$.

1. (**Randomized $k$-Path**) A simple path on $k$ vertices in $G$ (if one exists) can be found in randomized time $O((2e)^k m)$ with constant success probability.
2. (**Deterministic $k$-Path**) Using explicit $k$-perfect hash families of size $2^{O(k)} \log n$, a simple path on $k$ vertices can be found deterministically in time $2^{O(k)} m \log n$.
3. (**Bounded-Treewidth Subgraphs**) For any $k$-vertex pattern graph $H$ of treewidth $t$, deciding whether $G$ contains a subgraph isomorphic to $H$ takes randomized time $2^{O(k)} n^{t+1}$ and deterministic time $2^{O(k)} n^{t+1} \log n$.

## Depends on

- [Tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)
- [Tree-decomposition](../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md)

## Proof depends on

- [Nice tree decompositions](../tree-decomposition-dynamic-programming/nice-tree-decomposition.md)

## Expansion

Formalize vertex $k$-colorings $c : V \to [k]$, colorful $k$-paths (paths whose $k$ vertices receive all $k$ distinct colors), and $k$-perfect hash families $\mathcal{F}$ of functions $V \to [k]$ (for every $S \subseteq V$ of size $k$, some $f \in \mathcal{F}$ is injective on $S$). Prove: (1) dynamic programming over subsets $X \subseteq [k]$ and endpoints $v \in V$ finds a colorful $k$-path in $O(2^k m)$ time; (2) a uniformly random $k$-coloring makes any fixed $k$-path colorful with probability $k!/k^k > e^{-k}$, so $O(e^k)$ trials give constant success probability in $O((2e)^k m)$ time; and (3) derandomization via Fredman–Komlós–Szemerédi / Naor–Schulman–Srinivasan explicit $k$-perfect hash families of size $2^{O(k)} \log n$ yields deterministic time $2^{O(k)} m \log n$.

## Sources

- N. Alon, R. Yuster, and U. Zwick, "Color-coding", *Journal of the ACM* 42(4) (1995), 844–856 (conference version: *STOC 1994*, 326–335).
