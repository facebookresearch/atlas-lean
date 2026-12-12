# Shortest tours of solid grid graphs in polynomial time

**Question (TOPP 54).** Is there an algorithm that, given a finite set $V \subset \mathbb{Z}^2$ whose [grid graph](solid-grid-graphs-and-their-shortest-tours.md) $G[V]$ is connected and solid, with the points given by their integer coordinates in binary, computes the length of a [shortest tour](solid-grid-graphs-and-their-shortest-tours.md) of $G[V]$ in time polynomial in the input length?

## Depends on

- [Solid grid graphs and their shortest tours](solid-grid-graphs-and-their-shortest-tours.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed asks: "What is the complexity of finding a shortest tour in a solid planar grid graph?", and says that the induced shortest-path distances in the graph correspond to "'Manhattan' distances" (Statement); this page measures distance along the edges of the graph. On related results: Itai, Papadimitriou and Szwarcfiter "show that the problem is NP-complete in general planar grid graphs" (Origin); Umans and Lenhart "show that Hamiltonicity of a solid grid graph can be decided in polynomial time. Thus we can decide whether there is a tour of length equal to the number of vertices. In contrast, deciding Hamiltonicity is NP-hard in general planar grid graphs"; and Arkin et al. "observe that finding the shortest tour is polynomially solvable when restricted to thin grid graphs, i.e., grid graphs that do not contain an induced $2 \times 2$ square. This problem asks about replacing the thin restriction with the solid restriction" (Partial and Related Results).

## Sources

- [The Open Problems Project, problem 54](https://topp.openproblem.net/p54), source file `Problems/P.000054` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Origin, Status/Conjectures ("Open") and Partial and Related Results.
- A. Itai, C. H. Papadimitriou and J. L. Szwarcfiter, "Hamilton paths in grid graphs", *SIAM Journal on Computing* 11(4) (1982), 676–686.
- C. Umans and W. Lenhart, "Hamiltonian cycles in solid grid graphs", *Proceedings of the 38th Annual Symposium on Foundations of Computer Science* (FOCS 1997), 496–505.
