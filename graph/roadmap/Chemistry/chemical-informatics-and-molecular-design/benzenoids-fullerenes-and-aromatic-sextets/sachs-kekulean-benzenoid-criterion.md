# Sachs's peak–valley criterion and cut conditions for Kekuléan benzenoids

A benzenoid system has a Kekulé structure exactly when it has as many peaks as valleys and its peaks can be joined to its valleys by pairwise disjoint monotone paths; a Kekuléan benzenoid moreover satisfies a colour-balance inequality along every straight cut segment.

Use the hexagonal lattice with vertical edges, benzenoid systems $B$, the black and white colouring, Kekulé structures, peaks, valleys and monotone paths as in [Benzenoid system and Kekulé structures](benzenoid-system-and-kekule-structures.md), with $n_{\mathrm b}(X)$ and $n_{\mathrm w}(X)$ the numbers of black and white vertices of a subgraph $X$. A *cut segment* of $B$ is a straight line segment whose two endpoints are midpoints of edges of the perimeter, which lies inside $B$ except for its endpoints, which passes through the midpoints of the edges it crosses, and which is perpendicular to every edge it meets, including both endpoint edges. The set $S$ of the edges it meets, both endpoint edges included, consists of parallel edges whose black ends all lie on the same side of the segment; deleting $S$ leaves exactly two components, and $B_S$ denotes the one containing the black ends of the edges of $S$.

**Theorem.** For a benzenoid system $B$:

1. $B$ has a Kekulé structure if and only if $B$ has $k$ peaks and $k$ valleys for some $k$ and there are $k$ pairwise vertex-disjoint monotone paths each joining a peak to a valley.
2. If $B$ has a Kekulé structure, then $n_{\mathrm b}(B)=n_{\mathrm w}(B)$ and, for every cut segment with edge set $S$,

$$0\le n_{\mathrm b}(B_S)-n_{\mathrm w}(B_S)\le\lvert S\rvert .$$

## Context

Research-level mathematical chemistry. Sachs gave a simple algorithm deciding whether a hexagonal system has a perfect matching, and the cut conditions of (2) as a necessary condition, conjecturing that the cut conditions of (2) are also sufficient; Zhang, Chen and Guo gave counterexamples to that conjecture and obtained a necessary and sufficient condition for a hexagonal system to have a perfect matching. The balance condition $n_{\mathrm b}=n_{\mathrm w}$ alone is not sufficient: there are balanced non-Kekuléan benzenoids, the subject of Cyvin and Gutman's Chapter 5.

## Depends on

- [Benzenoid system and Kekulé structures](benzenoid-system-and-kekule-structures.md)

## Proof depends on

- [John–Sachs determinant theorem for Kekulé counts of benzenoids](john-sachs-determinant-theorem-for-benzenoids.md)

## Proof sketch

(1) is the bijection between Kekulé structures and disjoint peak-to-valley monotone path families in the John–Sachs theorem, together with $n_{\mathrm b}-n_{\mathrm w}=p-v$ for $p$ peaks and $v$ valleys, once the colours are chosen so that peaks are black (with the other choice the sign reverses). (2) A perfect matching of a bipartite graph needs $n_{\mathrm b}=n_{\mathrm w}$. In a perfect matching every white vertex of $B_S$ is matched inside $B_S$, because an edge of $S$ has its white end outside $B_S$, and every edge leaving $B_S$ lies in $S$; so the black vertices of $B_S$ matched outside $B_S$ are matched along edges of $S$, and $n_{\mathrm b}(B_S)-n_{\mathrm w}(B_S)$ is the number of matched edges of $S$, which lies between $0$ and $\lvert S\rvert$.

## Sources

- Horst Sachs, *Perfect matchings in hexagonal systems*, Combinatorica 4 (1984), no. 1, 89–99. <https://doi.org/10.1007/bf02579161>
- Zhang Fuji, Chen Rongsi and Guo Xiaofeng, *Perfect matchings in hexagonal systems*, Graphs and Combinatorics 1 (1985), no. 1, 383–386. <https://doi.org/10.1007/bf02582965>
- S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in Chemistry, vol. 46, Springer, 1988, Ch. 5 (*Non-Kekuléan and Essentially Disconnected Benzenoid Systems*, pp. 51–58). <https://doi.org/10.1007/978-3-662-00892-8>
