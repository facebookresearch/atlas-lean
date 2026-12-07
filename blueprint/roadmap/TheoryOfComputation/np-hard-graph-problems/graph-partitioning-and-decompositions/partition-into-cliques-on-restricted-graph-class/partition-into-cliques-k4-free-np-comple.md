# PARTITION INTO CLIQUES ON K_4-FREE GRAPHS is NP-complete

The decision problem PARTITION INTO CLIQUES ON $K_4$-FREE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO CLIQUES belongs to NP for K₄-free graphs](partition-into-cliques-k4-free-mem-np.md), and [SAT reduces to PARTITION INTO CLIQUES for K₄-free graphs](sat-dec-poly-many-one-red-partition-into-7.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO CLIQUES ON K_4-FREE GRAPHS as a decision problem](partition-into-cliques-k4-free-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO CLIQUES belongs to NP for K₄-free graphs](partition-into-cliques-k4-free-mem-np.md)
- [SAT reduces to PARTITION INTO CLIQUES for K₄-free graphs](sat-dec-poly-many-one-red-partition-into-7.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES, comment: remains NP-complete for graphs containing no complete subgraphs on 4 vertices (see the construction for PARTITION INTO TRIANGLES in Chapter 3, Theorem 3.7).
- R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer Computations*, Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9 (the unrestricted problem, there called CLIQUE COVER).
