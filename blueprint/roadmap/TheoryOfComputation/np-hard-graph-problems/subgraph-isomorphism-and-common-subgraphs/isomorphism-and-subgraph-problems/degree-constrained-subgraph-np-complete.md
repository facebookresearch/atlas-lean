# DEGREE CONSTRAINED SUBGRAPH is NP-complete

The DEGREE CONSTRAINED SUBGRAPH decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DEGREE CONSTRAINED SUBGRAPH belongs to NP](degree-constrained-subgraph-mem-np.md), and [SAT reduces to DEGREE CONSTRAINED SUBGRAPH](sat-dec-poly-many-one-red-degree-constra.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DEGREE CONSTRAINED SUBGRAPH as a decision problem](degree-constrained-subgraph-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DEGREE CONSTRAINED SUBGRAPH belongs to NP](degree-constrained-subgraph-mem-np.md)
- [SAT reduces to DEGREE CONSTRAINED SUBGRAPH](sat-dec-poly-many-one-red-degree-constra.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6 (1985), 145-159, doi:10.1016/0196-6774(85)90025-2, problem [4] DEGREE CONSTRAINED SUBGRAPH (reference: Plesník and Wawruch; transformation from EXACT COVER BY 3-SETS).
- J. Plesník and A. Wawruch, "On the complexity of finding degree constrained subgraphs", Acta Math. Universitatis Comenianae 40 (1982), 215-218, as cited by the column (not available).
- G. Gutin, E. J. Kim, A. Soleimanfallah, S. Szeider and A. Yeo, "Parameterized complexity results for general factors in bipartite graphs with an application to constraint programming", Algorithmica 64 (2012), 112-125, doi:10.1007/s00453-011-9548-8 (the NP-hard GENERAL FACTOR problem).
