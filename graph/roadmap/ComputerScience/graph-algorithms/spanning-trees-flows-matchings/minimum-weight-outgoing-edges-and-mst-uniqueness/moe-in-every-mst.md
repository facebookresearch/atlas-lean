# With distinct weights every MOE lies in every MST

If $G$ is a finite connected simple graph with pairwise distinct real edge weights, then every nonempty proper vertex set $S$ has a unique minimum-weight outgoing edge (MOE) $e_S$, and $e_S$ belongs to every minimum spanning tree (MST) of $G$.

## Proof sketch

If an MST $T$ omitted $e_S$, the exchange of the blue rule would strictly decrease the weight, because the crossing edge $e'$ of $T$ is heavier than $e_S$.

## Depends on

- [Minimum-weight outgoing edges of a vertex set](minimum-weight-outgoing-edge.md)
- [Minimum spanning trees via graphs on the whole vertex set](is-minimum-spanning-tree-iff.md)

## Proof depends on

- [The blue rule: adding an MOE preserves extendability to an MST](blue-rule.md)

## Sources

- R. G. Gallager, P. A. Humblet and P. M. Spira, "A Distributed Algorithm for Minimum-Weight Spanning Trees", ACM Transactions on Programming Languages and Systems 5(1), 1983.
