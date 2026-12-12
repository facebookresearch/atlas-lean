# EULERIAN CIRCUIT WITH TURNING COSTS is NP-complete

The decision problem [EULERIAN CIRCUIT WITH TURNING COSTS](eulerian-turning-cost-dec.md) belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

**Setting.** In DNA origami a single scaffold strand is routed through a target structure and pinned by staple strands. When the target is a graph-like wireframe (a $1$-complex), a scaffold route that traverses every edge once is an Eulerian circuit, and the geometric cost of how the strand turns at each vertex matters. The decision problem asks, for an Eulerian multigraph with a non-negative rational turning cost on each pairing of edges at each of its vertices and a non-negative rational bound, whether the multigraph has an Eulerian circuit whose turning cost is at most that bound.

The proof has two independent parts: [EULERIAN CIRCUIT WITH TURNING COSTS belongs to NP](eulerian-turning-cost-dec-mem-np.md), and [SAT reduces to EULERIAN CIRCUIT WITH TURNING COSTS](sat-dec-poly-many-one-red-eulerian-turni.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Remarks

The source's claims beyond the statement above. Its Proposition 1 and Theorem 1 (Section 3), which build from a 3-SAT instance $I$ with $n$ distinct literals and $r$ clauses, in $O(nr^2)$ time, an Eulerian graph with turning costs in $\{0, 1\}$ that has a zero-cost Eulerian circuit exactly when $I$ is satisfiable, are stated for the zero-cost special case by [SAT reduces to ZERO-COST EULERIAN CIRCUIT WITH 0/1 TURNING COSTS](sat-dec-poly-many-one-red-zero-one-euler.md); with its Observation 1 (Section 3) and Theorem 4 (Section 5), which keep that case hard on graphs of maximum degree at most $8$, they are stated by [SAT reduces to the zero-cost problem on maximum degree eight](sat-dec-poly-many-one-red-zero-one-euler-2.md). Its Theorem 2 (Section 4), which turns the search for an Eulerian circuit of minimum turning cost into a travelling salesman problem on the line graph of the twice-subdivided graph, is stated by [Optimal Hamiltonian cycles give optimal Eulerian circuits](exists-is-optimal-eulerian-circuit-of-is.md), and its Theorem 3 (Section 5), the four-regular plane case in which the crossing transition at every vertex is prohibited, by [Minimum-cost A-trails of four-regular plane graphs in polynomial time](plane-atrail-turning-cost-dec-mem-p.md). Its Corollary 2 (Section 3) is "Problem 1 is NP-hard", where its Problem 1 asks for an Eulerian circuit of minimum turning cost.

## Depends on

- [EULERIAN CIRCUIT WITH TURNING COSTS as a decision problem](eulerian-turning-cost-dec.md)
- [NP-complete decision problems](../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EULERIAN CIRCUIT WITH TURNING COSTS belongs to NP](eulerian-turning-cost-dec-mem-np.md)
- [SAT reduces to EULERIAN CIRCUIT WITH TURNING COSTS](sat-dec-poly-many-one-red-eulerian-turni.md)
- [Cook–Levin theorem](../../../../TheoryOfComputation/np-completeness/cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../TheoryOfComputation/np-completeness/satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Joanna A. Ellis-Monaghan, Andrew McDowell, Iain Moffatt, Greta Pangborn, "DNA origami and the complexity of Eulerian circuits with turning costs", *Natural Computing* 14(3) (2015), 491–503, <https://doi.org/10.1007/s11047-014-9457-2>; read in arXiv:1309.4662v3, Definition 1 and Problems 1 and 2 (Section 2), Proposition 1, Theorem 1 and Corollaries 1 and 2 (Section 3), <https://doi.org/10.48550/arXiv.1309.4662>. The published version was not read, and its numbering was not compared with the preprint's.
