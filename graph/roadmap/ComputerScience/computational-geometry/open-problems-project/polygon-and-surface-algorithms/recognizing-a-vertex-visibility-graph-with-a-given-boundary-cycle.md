# Recognizing a vertex visibility graph with a given boundary cycle

**Question (TOPP 17).** The input is a simple graph $G$ on $\{0, \dots, n-1\}$ together with a Hamiltonian cycle $C$ of $G$, written $c_0, c_1, \dots, c_{n-1}$; the cycle is part of the input. The problem asks whether there is a [simple polygon](../../polygons-and-triangulations/simple-polygons.md) with vertices $w_0, \dots, w_{n-1}$ in boundary order such that, for all $k \ne l$, the vertices $c_k$ and $c_l$ are adjacent in $G$ exactly when $w_k$ and $w_l$ see each other, that is, whether $G$ is the [vertex visibility graph](vertex-visibility-graph-of-a-simple-polygon.md) of some simple polygon whose boundary cycle is $C$. Is this decision problem in [P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)?

## Depends on

- [Vertex visibility graph of a simple polygon](vertex-visibility-graph-of-a-simple-polygon.md)
- [Graph with a Hamiltonian cycle](../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-cycle.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed reads: "Given a visibility graph $G$ and a Hamiltonian circuit $C$, determine in polynomial time whether there is a simple polygon whose vertex visibility graph is $G$, and whose boundary corresponds to $C$" (Statement), and "The problem is not even known to be in NP, although it is for 'pseudo-polygon' visibility graphs" (Partial and Related Results). O'Rourke (§7.2) records that "ElGindy and Avis posed the problem of determining whether a given graph can be embedded in the plane as a visibility graph with a given Hamiltonian cycle forming the boundary of the polygon", that "Equivalently, we can assume the vertices of the given graph are labeled $1, \dots, n$ such that the path $(1, \dots, n)$ forms a Hamiltonian cycle", and that "Even in this (apparently) easier form, the problem remains unsolved".

## Sources

- [The Open Problems Project, problem 17](https://topp.openproblem.net/p17), source file `Problems/P.000017` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures ("Open") and Partial and Related Results.
- J. O'Rourke, *Art Gallery Theorems and Algorithms*, Oxford University Press, 1987, <https://www.science.smith.edu/~jorourke/books/ArtGalleryTheorems/>: §7.2, the visibility graph reconstruction problem.
