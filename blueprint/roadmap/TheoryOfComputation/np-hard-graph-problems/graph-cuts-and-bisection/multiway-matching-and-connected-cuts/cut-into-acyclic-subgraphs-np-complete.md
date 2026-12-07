# CUT INTO ACYCLIC SUBGRAPHS is NP-complete

The decision problem CUT INTO ACYCLIC SUBGRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CUT INTO ACYCLIC SUBGRAPHS belongs to NP](cut-into-acyclic-subgraphs-mem-np.md), and [3SAT reduces to CUT INTO ACYCLIC SUBGRAPHS](sat3-dec-poly-many-one-red-cut-into-acyc.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CUT INTO ACYCLIC SUBGRAPHS as a decision problem](cut-into-acyclic-subgraphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CUT INTO ACYCLIC SUBGRAPHS belongs to NP](cut-into-acyclic-subgraphs-mem-np.md)
- [3SAT reduces to CUT INTO ACYCLIC SUBGRAPHS](sat3-dec-poly-many-one-red-cut-into-acyc.md)
- [3SAT is NP-complete](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 3 (1982), 182-195, doi:10.1016/0196-6774(82)90018-9, problem [7] CUT INTO ACYCLIC SUBGRAPHS (reference: P. Gács, "Partitioning a directed graph into two acyclic subgraphs is NP-complete", manuscript (1981); transformation from 3SAT).
- D. Bokal, G. Fijavž, M. Juvan, P. M. Kayll and B. Mohar, "The circular chromatic number of a digraph", J. Graph Theory 46 (2004), 227-240, doi:10.1002/jgt.20003.
