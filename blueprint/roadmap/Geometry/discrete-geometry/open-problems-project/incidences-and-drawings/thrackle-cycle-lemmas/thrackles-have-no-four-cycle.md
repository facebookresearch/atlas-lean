# A thrackle has no four-cycle

Let $G$ be a finite simple graph that admits a thrackle drawing in the plane in the convention of Lovász, Pach, and Szegedy. Vertices are distinct points, and each edge is a Jordan arc joining its endpoints and passing through no other vertex. Incident edges meet only at their common endpoint, nonincident edges meet exactly once in a proper crossing, and no three edges have a common interior crossing. Then $G$ contains no cycle of length four, whether induced or not.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md), with the additional convention excluding common interior crossings of three edges.
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md).

## Proof depends on

- [Jordan curve separation](../../../../../Topology/not-yet-classified/jordan-curve-separation.md), used in the argument sketched in the authors' preprint.

## Expansion

The proof paragraph at Lemma 2.1 treats only part (ii). Fulek and Pach's published Lemma 4 states the stronger four-cycle exclusion for quasi-thrackles and leaves its proof to the reader. Record the restriction of a thrackle drawing to a cycle subgraph, and give a sourced or checked account of the plane argument: construct the Jordan curves from portions of edges and justify how the parity of crossings of the remaining arc determines the side of each curve on which its endpoint lies. The proof of Lemma 4 in the authors' unrefereed §5, Figure 4, can guide that expansion but does not settle a separate crossing-parity lemma.

## Sources

- L. Lovász, J. Pach, and M. Szegedy, [*On Conway's Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), 369–376, §1, pp. 369–370 (drawing convention), and §2, Lemma 2.1(i), p. 371.
- R. Fulek and J. Pach, [*A computational approach to Conway's thrackle conjecture*](https://doi.org/10.1007/978-3-642-18469-7_21), [authors' copy of the proceedings paper](https://users.renyi.hu/~pach/publications/thrackleLNCS0080910.pdf), §1, p. 1 of the PDF (restriction to subgraphs).
- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §4, Lemma 4, p. 164.
- Fulek and Pach, [authors' unrefereed version, arXiv:1708.08037v1](https://arxiv.org/pdf/1708.08037v1), §5, proof of Lemma 4 and Figure 4, p. 9 (guide to the expansion only).
