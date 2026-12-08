# PARTITION INTO HAMILTONIAN SUBGRAPHS is NP-complete

The decision problem PARTITION INTO HAMILTONIAN SUBGRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO HAMILTONIAN SUBGRAPHS belongs to NP](partition-into-hamiltonian-subgraphs-mem.md), and [SAT reduces to PARTITION INTO HAMILTONIAN SUBGRAPHS](sat-dec-poly-many-one-red-partition-into-5.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO HAMILTONIAN SUBGRAPHS as a decision problem](partition-into-hamiltonian-subgraphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO HAMILTONIAN SUBGRAPHS belongs to NP](partition-into-hamiltonian-subgraphs-mem.md)
- [SAT reduces to PARTITION INTO HAMILTONIAN SUBGRAPHS](sat-dec-poly-many-one-red-partition-into-5.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT13] PARTITION INTO HAMILTONIAN SUBGRAPHS (credited there to L. G. Valiant, unpublished).
- B. Manthey, "On approximating restricted cycle covers", SIAM Journal on Computing 38 (2008), 181-206, doi:10.1137/060676003 (Section 1: deciding whether a directed graph has a cycle cover all of whose cycles have length at least three is NP-complete, citing Garey and Johnson).
