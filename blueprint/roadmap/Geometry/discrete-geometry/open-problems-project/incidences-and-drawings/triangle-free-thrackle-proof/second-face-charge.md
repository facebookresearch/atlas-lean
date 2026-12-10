# The 1/24 transfer between large faces

Let $G$ be a finite simple, $2$-connected, nonbipartite, triangle-free graph on $n>3$ vertices that admits a topological thrackle drawing. Fix a parity embedding of $G$ in the real projective plane. Exclude the case where $G$ has $12$ vertices and $14$ edges. Call a face large if its size is at least $8$. Two distinct faces are neighbors if their facial walks traverse a common edge. Begin with the first face charges (size, followed by the $1/6$ transfer from a large face to a size-$6$ face across each edge separating them).

Every large face whose first charge is at least $43/6$ sends $1/24$ to each of its large neighbors. Apply the transfers using eligibility before any $1/24$ transfer. The second charge is the first charge plus all incoming transfers minus all outgoing transfers in this step.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md)
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md)
- [$k$-vertex-connected graph](../../../../../GraphTheory/paths-cycles-connectivity/vertex-connectivity/is-vertex-connected.md), with $k=2$
- [Bipartite graphs are the graphs without odd cycles](../../../../../GraphTheory/social-networks/balance-of-signed-graphs/is-bipartite-iff-forall-is-cycle-even.md)
- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md)
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md)
- [First face charge in the thrackle edge bound](../first-face-charge-in-the-thrackle-edge-bound.md).

## Proof depends on

This specifies the transfer rule, not a lower bound on the resulting charge.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §2, definition of neighboring faces, p. 161, and §3, first discharging step and the paragraph after Proposition 2, p. 163.
