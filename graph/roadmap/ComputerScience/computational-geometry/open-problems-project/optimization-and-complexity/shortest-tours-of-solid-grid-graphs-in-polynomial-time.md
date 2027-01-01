# Shortest tours of solid grid graphs in polynomial time

**Question (TOPP 54).** Is there an algorithm that, given a finite set $V \subset \mathbb{Z}^2$ whose [grid graph](solid-grid-graphs-and-their-shortest-tours.md) $G[V]$ is connected and solid, with the points given by their integer coordinates in binary, finds a cyclic ordering of $V$ that is a [shortest tour](solid-grid-graphs-and-their-shortest-tours.md) of $G[V]$ and returns its length in time polynomial in the input length?

## Depends on

- [Solid grid graphs and their shortest tours](solid-grid-graphs-and-their-shortest-tours.md)

## Proof depends on

The question does not assume an answer.

## Remarks

TOPP 54 asks for the complexity of finding a shortest tour in a solid grid graph, with the distances induced by shortest paths in the graph (Statement); this intrinsic distance can exceed the Manhattan distance between two lattice points. For $n \ge 3$, deciding whether there is a tour of length $n$ is deciding whether the graph has a Hamiltonian cycle. That decision problem is NP-complete for general grid graphs in the plane (Itai, Papadimitriou and Szwarcfiter) and solvable in polynomial time for solid ones (Umans and Lenhart); neither result settles the optimization problem of the question, finding a shortest cyclic ordering and its length even when no tour of length $n$ exists. For connected solid grid graphs that are also thin (no unit square of four vertices), a shortest tour can be found in polynomial time (Arkin et al., as cited in TOPP 54, Partial and Related Results).

## Sources

- [The Open Problems Project, problem 54](https://topp.openproblem.net/p54), source file `Problems/P.000054` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Origin, Status/Conjectures and Partial and Related Results.
- A. Itai, C. H. Papadimitriou and J. L. Szwarcfiter, "Hamilton paths in grid graphs", *SIAM Journal on Computing* 11(4) (1982), 676–686.
- C. Umans and W. Lenhart, "Hamiltonian cycles in solid grid graphs", *Proceedings of the 38th Annual Symposium on Foundations of Computer Science* (FOCS 1997), 496–505.
