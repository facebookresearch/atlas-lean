# Every face has first charge at least seven

Let $G$ be a finite simple, $2$-connected, nonbipartite, triangle-free graph on $n>3$ vertices that admits a topological thrackle drawing. Fix a parity embedding of $G$ in the real projective plane. Give each face charge equal to its size, then transfer $1/6$ across every edge with a face of size at least $8$ on one side and a face of size $6$ on the other, from the larger face to the smaller one. Every face has charge at least $7$ after this step.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md)
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md)
- [$k$-vertex-connected graph](../../../../../GraphTheory/paths-cycles-connectivity/vertex-connectivity/is-vertex-connected.md), with $k=2$
- [Bipartite graphs are the graphs without odd cycles](../../../../../GraphTheory/social-networks/balance-of-signed-graphs/is-bipartite-iff-forall-is-cycle-even.md)
- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md)
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md)
- [First face charge in the thrackle edge bound](../first-face-charge-in-the-thrackle-edge-bound.md).

## Proof depends on

- [The only short face sizes in the projective-plane case](short-face-sizes.md).
- [Short facial walks in a parity-embedded thrackle](../short-facial-walks-in-parity-embedded-thrackles.md): the argument counts bad edges along the short cycles.

## Expansion

Record the exclusion of two distinct $6$-cycles sharing a vertex, which the proceedings attribute to reference [4]. Check the passage from the forbidden dumbbells of [4] to the assertion for arbitrary intersections. For the face argument, account for two faces with the same facial cycle, show why every $6$-face has a large face on the other side of each edge, and give the bad-edge count on an $8$-face, including the possibility of eight bad edges.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, first discharging step and paragraph before Proposition 2, p. 163; the preceding choice of parity embedding is on p. 162.
- R. Fulek and J. Pach, [authors' copy of *A Computational Approach to Conway's Thrackle Conjecture*](https://archiveweb.epfl.ch/dcg.epfl.ch/wp-content/uploads/2018/10/thrckl.pdf), §1, p. 1, for the definition of dumbbells, and §4, Lemma 6, p. 9, for the computational exclusion of the specified dumbbells. The journal citation is [*Computational Geometry* 44 (2011), 345–355](https://doi.org/10.1016/j.comgeo.2011.02.001).
