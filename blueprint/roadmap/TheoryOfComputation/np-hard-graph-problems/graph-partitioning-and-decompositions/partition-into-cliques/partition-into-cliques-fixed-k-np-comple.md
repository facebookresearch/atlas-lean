# NP-completeness of partitioning a graph into at most $k$ cliques

Fix a natural number $k \ge 3$. Given a simple graph on at least $k$ vertices, decide whether its vertices can be partitioned into at most $k$ cliques. The encoded instance must carry the bound $k$; malformed inputs are rejected. For each such fixed $k$, this decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO CLIQUES belongs to NP for every fixed `K ≥ 3`](partition-into-cliques-fixed-k-mem-np.md), and [SAT reduces to PARTITION INTO CLIQUES for every fixed `K ≥ 3`](sat-dec-poly-many-one-red-partition-into.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO k CLIQUES as a decision problem](partition-into-cliques-fixed-kdec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO CLIQUES belongs to NP for every fixed `K ≥ 3`](partition-into-cliques-fixed-k-mem-np.md)
- [SAT reduces to PARTITION INTO CLIQUES for every fixed `K ≥ 3`](sat-dec-poly-many-one-red-partition-into.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES, comment: remains NP-complete for all fixed `K ≥ 3`; solvable in polynomial time for `K ≤ 2`.
- R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer Computations*, Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9 (CLIQUE COVER, by transformation from GRAPH K-COLORABILITY).
- M. R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph problems", Theoretical Computer Science 1 (1976), 237-267, doi:10.1016/0304-3975(76)90059-1 (GRAPH 3-COLORABILITY).
