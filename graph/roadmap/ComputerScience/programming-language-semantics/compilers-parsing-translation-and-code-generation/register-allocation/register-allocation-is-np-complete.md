# Register allocation is NP-complete

**Theorem (Chaitin et al.).** The [core register allocation problem](interference-graphs.md), with the number $K$ of registers part of the input, is NP-complete.

It is in NP because a register assignment is a certificate whose validity is checked against the interference graph in polynomial time. Hardness is by reduction from [graph coloring](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/colorings-and-partitions-into-cliques-and-subgraphs/graph-coloring/graph-coloring-np-complete.md): from a finite undirected graph $G$ and a number $k$ one builds, in polynomial time, a program $P$ and a register count $K$ such that $P$ can be allocated to $K$ registers exactly when $G$ is $k$-colorable. The constructions in the literature add auxiliary temporaries, so the interference graph is not literally the input graph.

## Depends on

- [Interference graphs](interference-graphs.md)

## Proof depends on

- [GRAPH COLORING is NP-complete](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/colorings-and-partitions-into-cliques-and-subgraphs/graph-coloring/graph-coloring-np-complete.md)
- [Every finite graph is the interference graph of a program](every-finite-graph-is-the-interference-graph-of-a-program.md), for the reduction
- [Live-variables analysis](../../static-analysis/live-variables-analysis.md), for computing the interference graph in polynomial time

## Remarks

- **A fixed number of registers.** The problem remains NP-complete for every fixed number $K\ge4$ of registers (Bouchez, Darte, Guillon and Rastello, Section 2). For a finite undirected graph $G$ in which every vertex lies on an edge, the program of [A program whose interference graph is a graph plus a universal vertex](program-whose-interference-graph-is-a-graph-plus-a-universal-vertex.md) can be allocated to $k+1$ registers exactly when $G$ is $k$-colorable: a $k$-coloring of $G$ and a new color for the extra vertex give an assignment, and conversely the register of the extra vertex is used by no other vertex. For $k\ge1$, vertices on no edge can be deleted without changing $k$-colorability, and GRAPH $k$-COLORABILITY is NP-complete for every fixed $k\ge3$ ([$k=3$](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/colorings-and-partitions-into-cliques-and-subgraphs/graph-3-coloring/part-09/col3-dec-np-complete.md), [$k\ge4$](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/colorings-and-partitions-into-cliques-and-subgraphs/graph-coloring/fixed-kcolorability-np-complete.md)).
- **One register per live range.** Each temporary keeps one register for its whole live range: there is no live-range splitting and no spilling, and the program, its control-flow graph included, is not changed. According to Bouchez, Darte, Guillon and Rastello, the proof also covers live-range splitting, but only when the program has critical edges that may not be split (Section 2, PDF p. 3). With splitting allowed one can color the SSA live ranges and reconcile colors at joins by moves or swaps (Section 3, PDF p. 3). This does not decide the original allocation, with unsplit live ranges and no program changes. Subdividing edges need not reduce the original graph's chromatic number.
- **SSA form.** For programs in [strict SSA form](optimal-coloring-of-ssa-interference-graphs.md) the problem is solvable in polynomial time, and it is NP-complete again [after classical SSA elimination](register-allocation-after-classical-ssa-eliminati.md).

## Sources

- F. M. Q. Pereira and J. Palsberg, "Register allocation after classical SSA elimination is NP-complete", *Foundations of Software Science and Computation Structures (FoSSaCS 2006)*, <https://web.cs.ucla.edu/~palsberg/paper/fossacs06.pdf>: the abstract and Section 1.2 (register allocation for strict programs in SSA form in polynomial time, and NP-completeness after classical SSA elimination); Section 1.1, the definition of the core register allocation problem, with $K$ part of the input, and the statement that Chaitin et al. showed it NP-complete by a reduction from graph coloring whose essence is that every graph is the interference graph of some program.
- F. Bouchez, A. Darte, C. Guillon and F. Rastello, "Register allocation: what does the NP-completeness proof of Chaitin et al. really prove?", Annual Workshop on Duplicating, Deconstructing, and Debunking (WDDD 2006), held with ISCA 2006, Boston (refereed workshop proceedings), <https://pharm.ece.wisc.edu/wddd/2006/papers/wddd_05.pdf>: Section 2 (the reduction from graph $k$-coloring, the equivalence with $k+1$ registers, NP-completeness for $k\ge4$ registers, and the absence of live-range splitting) and Section 3 (PDF p. 3).
- G. J. Chaitin, M. A. Auslander, A. K. Chandra, J. Cocke, M. E. Hopkins and P. W. Markstein, "Register allocation via coloring", *Computer Languages* 6 (1981) 47–57: Section 2 (register allocation as graph coloring and NP-completeness of graph $n$-colorability for $n>2$, p. 48) and Appendix 2 (p. 56).
- A. C. Myers, *Register Allocation*, lecture notes for CS 4120, Cornell University, 2022, <https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/regalloc/index.html>: section "Interference Graphs" (register allocation with $k$ registers as $k$-coloring of the interference graph, credited to Chaitin et al.).
- The reduction through the [page on interference graphs of arbitrary graphs](every-finite-graph-is-the-interference-graph-of-a-program.md), in place of the construction of Chaitin et al., is derived here.
