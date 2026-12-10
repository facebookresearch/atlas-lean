# The charge retained by a donor in the 1/24 step

Let $G$ be a finite simple, $2$-connected, nonbipartite, triangle-free graph on $n>3$ vertices that admits a topological thrackle drawing. Fix a parity embedding of $G$ in the real projective plane. Exclude the case where $G$ has $12$ vertices and $14$ edges. For a large face whose first charge is at least $43/6$, send $1/24$ to each distinct adjacent face of size at least $8$. A donor has at least $7+1/24$ left after its outgoing transfers. For a face of size $d\ge 9$, the charge left is at least $d-d/6\ge 7+1/2$.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md)
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md)
- [$k$-vertex-connected graph](../../../../../GraphTheory/paths-cycles-connectivity/vertex-connectivity/is-vertex-connected.md), with $k=2$
- [Bipartite graphs are the graphs without odd cycles](../../../../../GraphTheory/social-networks/balance-of-signed-graphs/is-bipartite-iff-forall-is-cycle-even.md)
- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md)
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md)
- [First face charge in the thrackle edge bound](../first-face-charge-in-the-thrackle-edge-bound.md).
- [The 1/24 transfer between large faces](second-face-charge.md).

## Proof depends on

- [Even faces in the embeddings for the thrackle edge bound](even-faces.md).
- [Short facial walks in a parity-embedded thrackle](../short-facial-walks-in-parity-embedded-thrackles.md).

## Expansion

Record the count of outgoing transfers by face size. For size $8$, distinguish the case of five edges incident to a $6$-face from the case of fewer such edges. For a longer facial walk, justify the combined first- and second-step loss bound by counting edge incidences, allowing a repeated edge and more than one edge to the same neighbor.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, choice of embedding, p. 162, and the paragraph immediately after Proposition 2, p. 163.
