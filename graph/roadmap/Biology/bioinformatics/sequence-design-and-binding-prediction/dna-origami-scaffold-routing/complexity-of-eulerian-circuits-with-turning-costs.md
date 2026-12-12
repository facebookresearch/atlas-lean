# EULERIAN CIRCUIT WITH TURNING COSTS is NP-complete

The decision problem [EULERIAN CIRCUIT WITH TURNING COSTS](eulerian-turning-cost-dec.md) belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

**Setting.** In DNA origami a single scaffold strand is routed through a target structure and pinned by staple strands. When the target is a graph-like wireframe (a $1$-complex), a scaffold route that traverses every edge once is an Eulerian circuit, and the geometric cost of how the strand turns at each vertex matters. The decision problem asks, for a loopless Eulerian multigraph with a non-negative rational turning cost on each pairing of edges at each of its vertices and a non-negative rational bound, whether the multigraph has an Eulerian circuit whose turning cost is at most that bound. The source's graphs may have loops (Section 2); the instances of this decision problem have none, so the half-edges at a vertex are the edges incident with it.

The proof has two independent parts: [EULERIAN CIRCUIT WITH TURNING COSTS belongs to NP](eulerian-turning-cost-dec-mem-np.md), and [SAT reduces to EULERIAN CIRCUIT WITH TURNING COSTS](sat-dec-poly-many-one-red-eulerian-turni.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Remarks

The source's claims beyond the statement above. Each is quoted from the preprint read, with the page of this folder that states part of it where there is one.

> Proposition 1 Given a 3-SAT expression $I$ where $n$ is the number of distinct literals and $r$ is the number of clauses in the expression, then $G_I$, the Eulerian graph with turning costs of $I$, may be constructed in $O(nr^2)$ time.

— Ellis-Monaghan, McDowell, Moffatt and Pangborn, arXiv:1309.4662v3, Section 3.2. With their Theorem 1 (Section 3.3) it gives the reduction of [SAT reduces to ZERO-COST EULERIAN CIRCUIT WITH 0/1 TURNING COSTS](sat-dec-poly-many-one-red-zero-one-euler.md), which states that a polynomial-time many-one reduction from SAT to the zero-cost problem with turning costs in $\{0, 1\}$ exists, and neither the running-time bound nor the construction from a 3-SAT instance.

> Observation 1 Given a 3-SAT instance $I$, we may assume without loss of generality that any vertex $x_i$ in the $G_I$, Eulerian graph with turning costs of $I$ that is used in the proof of Theorem 1, has a degree that is not divisible by 4.

— ibid., Section 3.3.

> Theorem 4 Solving Problem 1 remains NP-hard even restricted to the class of graphs of maximum degree 8.

— ibid., Section 5.2; their Problem 1 asks for an Eulerian circuit of minimum turning cost. [SAT reduces to the zero-cost problem on maximum degree eight](sat-dec-poly-many-one-red-zero-one-euler-2.md) states that a polynomial-time many-one reduction from SAT to the zero-cost problem with turning costs in $\{0, 1\}$ on multigraphs of maximum degree at most $8$ exists; that is a decision problem, not the optimization problem of Theorem 4.

> Theorem 2 Given a graph $G$ with turning costs, there is an associated edge weighted graph that may be constructed in polynomial time such that applying the TSP to this graph yields an optimal Eulerian circuit for $G$.

— ibid., Section 4. [Optimal Hamiltonian cycles give optimal Eulerian circuits](exists-is-optimal-eulerian-circuit-of-is.md) states that a Hamiltonian cycle of least weight in the line graph of the twice-subdivided multigraph gives an Eulerian circuit of least turning cost, equal to that weight, and not that the weighted graph is constructed in polynomial time.

> Theorem 3 If $G$ is a 4-regular plane graph with a set of turning costs such that the crossing transitions are prohibited, then an optimal Eulerian circuit may be found in polynomial time.

— ibid., Section 5.1. [Minimum-cost A-trails of four-regular plane graphs in polynomial time](plane-atrail-turning-cost-dec-mem-p.md) states that the decision problem of that case belongs to P, and not that an optimal Eulerian circuit is found in polynomial time.

> Corollary 2 Problem 1 is NP-hard.

— ibid., Section 3.3; their Problem 1 asks for an Eulerian circuit of minimum turning cost.

## Depends on

- [EULERIAN CIRCUIT WITH TURNING COSTS as a decision problem](eulerian-turning-cost-dec.md)
- [NP-complete decision problems](../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EULERIAN CIRCUIT WITH TURNING COSTS belongs to NP](eulerian-turning-cost-dec-mem-np.md)
- [SAT reduces to EULERIAN CIRCUIT WITH TURNING COSTS](sat-dec-poly-many-one-red-eulerian-turni.md)
- [Cook–Levin theorem](../../../../TheoryOfComputation/np-completeness/cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../TheoryOfComputation/np-completeness/satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Joanna A. Ellis-Monaghan, Andrew McDowell, Iain Moffatt, Greta Pangborn, "DNA origami and the complexity of Eulerian circuits with turning costs", *Natural Computing* 14(3) (2015), 491–503, <https://doi.org/10.1007/s11047-014-9457-2>; read in arXiv:1309.4662v3, <https://arxiv.org/abs/1309.4662v3>: the conventions on graphs, Definition 1 and Problems 1 and 2 (Section 2), Proposition 1 (Section 3.2), Theorem 1, Corollaries 1 and 2 and Observation 1 (Section 3.3), Theorem 2 (Section 4), Theorem 3 (Section 5.1) and Theorem 4 (Section 5.2). The published version was not read, and its numbering was not compared with the preprint's.
