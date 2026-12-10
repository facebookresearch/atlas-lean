# A vertex-minimal counterexample is 2-connected

Let $G$ be a triangle-free finite simple graph with a topological thrackle drawing, $n>3$ vertices and $m>1.3984(n-1)$ edges. Assume no triangle-free finite simple graph with a topological thrackle drawing and between $4$ and $n-1$ vertices violates the same bound. Then $G$ is $2$-vertex-connected.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md): triangle-freeness.
- [$k$-vertex-connected graph](../../../../../GraphTheory/paths-cycles-connectivity/vertex-connectivity/is-vertex-connected.md), with $k=2$.

## Proof depends on

- [Characterization of 2-vertex-connected graphs](../../../../../GraphTheory/paths-cycles-connectivity/vertex-connectivity/is-vertex-connected-two-iff.md).

## Expansion

Record the exclusion of $4$-cycles in thrackles (Lovász–Pach–Szegedy, Lemma 2.1(i)), restriction of the thrackle drawing to subgraphs, and the edge-count argument for pieces meeting in at most one vertex. Give the small-order forest bounds separately, including pieces outside the $n>3$ induction domain, and account for an isolated vertex in the disconnected case.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, opening paragraph of the proof of Lemma 2, p. 162.
- L. Lovász, J. Pach, and M. Szegedy, [*On Conway's Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), §2, Lemma 2.1(i), p. 371.
