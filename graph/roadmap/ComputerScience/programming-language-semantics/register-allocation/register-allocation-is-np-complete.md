# Register allocation is NP-complete

**Theorem (Chaitin et al.; in the form of Bouchez, Darte, Guillon and Rastello).** The [core register allocation problem](interference-graphs.md), with the number $K$ of registers part of the input, is NP-complete. It remains NP-complete for every fixed number $K\ge4$ of registers.

The problem is the one solved by graph-coloring register allocation: given a program $P$ and a number $K$, can each temporary of $P$ be mapped to one of $K$ registers so that temporaries with interfering live ranges get different registers? Each temporary keeps one register for its whole live range: the variant proved has no live-range splitting and no spilling, and the program, its control-flow graph included, is not changed.

For a finite undirected graph $G$ in which every vertex lies on an edge, and a number $k$, the program $P_G$ built from $G$ in [A program whose interference graph is a graph plus a universal vertex](program-whose-interference-graph-is-a-graph-plus-a-universal-vertex.md) can be allocated to $k+1$ registers exactly when $G$ is $k$-colorable.

For programs in [strict SSA form](optimal-coloring-of-ssa-interference-graphs.md) the problem is solvable in polynomial time, and it is NP-complete again [after classical SSA elimination](register-allocation-after-classical-ssa-eliminati.md).

## Depends on

- [Interference graphs](interference-graphs.md)
- [NP-complete decision problems](../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)
- [GRAPH k-COLORABILITY as a decision problem](../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/graph-coloring/fixed-kcolorability-dec.md)
- [A program whose interference graph is a graph plus a universal vertex](program-whose-interference-graph-is-a-graph-plus-a-universal-vertex.md)

## Proof depends on

- [A program whose interference graph is a graph plus a universal vertex](program-whose-interference-graph-is-a-graph-plus-a-universal-vertex.md)
- [3-COLOR is NP-complete](../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/graph-3-coloring/part-09/col3-dec-np-complete.md)
- [GRAPH k-COLORABILITY is NP-complete](../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/graph-coloring/fixed-kcolorability-np-complete.md)
- [Live-variables analysis](../static-analysis/live-variables-analysis.md)

## Proof outline

The problem is in NP because a register assignment is a certificate whose validity is checked against the interference graph in polynomial time; the interference graph is computed from the program by [live-variables analysis](../static-analysis/live-variables-analysis.md) in polynomial time. Hardness is by reduction from graph coloring: a $k$-coloring of $G$ together with a new color for the extra vertex $x$ is a register assignment for $P_G$ with $k+1$ registers, and conversely $x$ takes a register that no vertex variable can use, so the other registers give a $k$-coloring of $G$. For $k\ge1$, vertices on no edge can be deleted without changing $k$-colorability. Since GRAPH $k$-COLORABILITY is NP-complete for every fixed $k\ge3$ ([3-COLOR](../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/graph-3-coloring/part-09/col3-dec-np-complete.md) and [GRAPH $k$-COLORABILITY for $k\ge4$](../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/graph-coloring/fixed-kcolorability-np-complete.md)), register allocation is NP-complete for every fixed $K=k+1\ge4$, and hence also with $K$ part of the input.

## Remarks

The source's claims beyond the statement above. Bouchez, Darte, Guillon and Rastello interpret the proof as follows: "It shows that it is NP-complete to decide if the variables of an arbitrary program can be assigned to k registers, even if live-range splitting is allowed, but only when the program has critical edges that we are not allowed to split (i.e., we cannot change the structure of the control flow graph and add new blocks)" (Section 2, PDF p. 3). In Section 3, they state: "When there are no critical edges, one can indeed go through SSA" and "At this stage, it is of course easy to decide if k registers are enough", since "Maxlive is obviously a lower bound for the minimal number of registers needed" and "this lower bound can be achieved by coloring" (Section 3, PDF p. 3). Chaitin et al. themselves state that "given an arbitrary graph it is possible to construct a program whose register allocation is formulated in terms of coloring this graph" and conclude that "some programs must give rise to serious coloring problems" (Section 2, p. 48).

## Sources

- F. Bouchez, A. Darte, C. Guillon and F. Rastello, "Register allocation: what does the NP-completeness proof of Chaitin et al. really prove?", Annual Workshop on Duplicating, Deconstructing, and Debunking (WDDD 2006), held with ISCA 2006, Boston (refereed workshop proceedings), <https://pharm.ece.wisc.edu/wddd/2006/papers/wddd_05.pdf>: Section 2 (the reduction from graph $k$-coloring, the equivalence with $k+1$ registers, NP-completeness for $k\ge4$ registers, and the absence of live-range splitting) and Section 3 (PDF p. 3).
- F. M. Q. Pereira and J. Palsberg, "Register allocation after classical SSA elimination is NP-complete", *Foundations of Software Science and Computation Structures (FoSSaCS 2006)*, <https://web.cs.ucla.edu/~palsberg/paper/fossacs06.pdf>: the abstract and Section 1.2 (register allocation for strict programs in SSA form in polynomial time, and NP-completeness after classical SSA elimination); Section 1.1, the definition of the core register allocation problem, with $K$ part of the input, and the statement that Chaitin et al. showed it NP-complete by a reduction from graph coloring whose essence is that every graph is the interference graph of some program.
- G. J. Chaitin, M. A. Auslander, A. K. Chandra, J. Cocke, M. E. Hopkins and P. W. Markstein, "Register allocation via coloring", *Computer Languages* 6 (1981) 47–57: Section 2 (register allocation as graph coloring and NP-completeness of graph $n$-colorability for $n>2$, p. 48) and Appendix 2 (p. 56).
- A. C. Myers, *Register Allocation*, lecture notes for CS 4120, Cornell University, 2022, <https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/regalloc/index.html>: section "Interference Graphs" (register allocation with $k$ registers as $k$-coloring of the interference graph, credited to Chaitin et al.).
