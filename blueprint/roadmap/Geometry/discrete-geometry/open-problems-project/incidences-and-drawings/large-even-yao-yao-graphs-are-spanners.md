# Yao–Yao graphs with an even cone count of at least 84 are spanners

For each integer $m\ge42$, there is a finite stretch bound $t_m$ such that $YY_{2m}(P)$ is a geometric $t_m$-spanner for every finite planar point set $P$. The bound depends on the cone count, not on the point set. Li and Zhan's Theorem 2 gives bounds with $t_m=6.03+O(m^{-1})$ as $m\to\infty$; it does not state that $6.03$ suffices for each $m\ge42$.

Use the sector convention of the theorem: the common polar axis is the positive horizontal direction, each sector includes its starting ray but not its ending ray, and ties are resolved consistently. Path lengths refer to the undirected graph after pruning, with Euclidean edge weights.

## Depends on

- [Incoming-edge pruning in a Yao–Yao graph](incoming-pruning-in-a-yao-yao-graph.md), using the left-closed convention of the source.
- [Geometric spanner](../../../../ComputerScience/computational-geometry/well-separated-pair-decompositions/geometric-spanner.md).

## Proof depends on

The intermediate graphs in the source are not the pruned graph itself. Their spanning and comparison bounds must be separated first.

## Expansion

- State the curved-trapezoid geometry used in §2 and the definitions of the overlapping and trapezoidal Yao graphs in §3.
- Prove the spanning estimate for the overlapping graph and its inclusion in the trapezoidal graph with the parameters used in the paper.
- State the path-length comparison from the trapezoidal graph to $YY_{2m}$ in §4. Combine its bound with the intermediate spanning estimate, retaining the hypothesis $m\ge42$ and the dependence on $m$.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, LIPIcs 57, 62:1–62:13, Theorem 2 and §§2–4.
