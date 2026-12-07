# Odd Yao–Yao graphs have no uniform stretch bound

Fix an integer $m\ge1$. For every finite $t\ge1$, there is a finite planar set $P$ for which the graph $YY_{2m+1}(P)$ is not a geometric $t$-spanner. The number of sectors is fixed as the point sets in the counterexample family vary. Use the convention of Jin, Li and Zhan's Definitions 2–3: sectors exclude their starting ray and include their ending ray, and incoming arcs are pruned before taking the undirected graph.

Consequently there is no cone-count threshold above which **every** count admits a stretch constant depending only on the count: odd counts occur above every threshold. This does not contradict the [large-even result](large-even-yao-yao-graphs-are-spanners.md).

## Depends on

- [Incoming-edge pruning in a Yao–Yao graph](incoming-pruning-in-a-yao-yao-graph.md), using the right-closed convention of the source.
- [Geometric spanner](../../../../ComputerScience/computational-geometry/well-separated-pair-decompositions/geometric-spanner.md).

## Proof depends on

A long path between two sites is insufficient by itself: the argument must rule out short alternatives surviving both arc-selection steps.

## Expansion

- Separate the recursive polygonal construction and its growing length estimate from the analysis of which arcs actually survive. The source treats the low odd counts separately from the higher-count construction.
- Record the ordering of the groups of normal points and the auxiliary-point step that eliminates long-range connections, without assuming all edges follow the intended polygonal path.
- Prove the lower bound for every path between the designated endpoints in the pruned graph. Compare it with their fixed Euclidean distance to obtain the quantifier over all $t$.

## Sources

- Y. Jin, J. Li and W. Zhan, [*Odd Yao-Yao Graphs are Not Spanners*](https://doi.org/10.4230/LIPIcs.SoCG.2018.49), SoCG 2018, LIPIcs 99, 49:1–49:15, Theorem 5 and the construction outline in §2.
