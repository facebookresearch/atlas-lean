# PARTITION INTO HAMILTONIAN SUBGRAPHS OF AT LEAST SIX VERTICES is NP-complete

The decision problem PARTITION INTO HAMILTONIAN SUBGRAPHS OF AT LEAST SIX VERTICES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO HAMILTONIAN SUBGRAPHS belongs to NP for undirected graphs and parts of size at least 6](partition-into-hamiltonian-subgraphs-und-8-2.md), and [SAT reduces to PARTITION INTO HAMILTONIAN SUBGRAPHS for undirected graphs and parts of size at least 6](sat-dec-poly-many-one-red-partition-into-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO HAMILTONIAN SUBGRAPHS OF AT LEAST SIX VERTICES as a decision problem](partition-into-hamiltonian-subgraphs-und-7.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO HAMILTONIAN SUBGRAPHS belongs to NP for undirected graphs and parts of size at least 6](partition-into-hamiltonian-subgraphs-und-8-2.md)
- [SAT reduces to PARTITION INTO HAMILTONIAN SUBGRAPHS for undirected graphs and parts of size at least 6](sat-dec-poly-many-one-red-partition-into-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT13] PARTITION INTO HAMILTONIAN SUBGRAPHS, comment (p. 193: for undirected graphs "it becomes NP-complete if we require that |V_i| ≥ 6", credited to C. H. Papadimitriou, private communication, 1978).
- P. Hell, D. G. Kirkpatrick, J. Kratochvíl and I. Kříž, "On restricted two-factors", SIAM Journal on Discrete Mathematics 1 (1988), 472-484, doi:10.1137/0401046 (deciding whether a graph has a two-factor with all cycle lengths in `L` is NP-complete unless every excluded length is 3 or 4; here the excluded lengths are 3, 4, 5), as recorded by B. Manthey, "On approximating restricted cycle covers", SIAM Journal on Computing 38 (2008), 181-206, doi:10.1137/060676003, Section 1.
