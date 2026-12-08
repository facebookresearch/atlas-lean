# PARTITION INTO AT MOST K HAMILTONIAN SUBGRAPHS (UNDIRECTED) is NP-complete

The decision problem PARTITION INTO AT MOST K HAMILTONIAN SUBGRAPHS (UNDIRECTED) belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO HAMILTONIAN SUBGRAPHS belongs to NP for undirected graphs with a bound `K` on the number of parts](partition-into-hamiltonian-subgraphs-und-4-2.md), and [SAT reduces to PARTITION INTO HAMILTONIAN SUBGRAPHS for undirected graphs with a bound `K` on the number of parts](sat-dec-poly-many-one-red-partition-into-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO AT MOST K HAMILTONIAN SUBGRAPHS (UNDIRECTED) as a decision problem](partition-into-hamiltonian-subgraphs-und-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO HAMILTONIAN SUBGRAPHS belongs to NP for undirected graphs with a bound `K` on the number of parts](partition-into-hamiltonian-subgraphs-und-4-2.md)
- [SAT reduces to PARTITION INTO HAMILTONIAN SUBGRAPHS for undirected graphs with a bound `K` on the number of parts](sat-dec-poly-many-one-red-partition-into-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT13] PARTITION INTO HAMILTONIAN SUBGRAPHS, comment (p. 193: the undirected problem with `|V_i| ≥ 3` is solvable by matching, "However, it becomes NP-complete ... if the instance includes an upper bound K on k"), and problem [GT37] HAMILTONIAN CIRCUIT, the case `K = 1` for nonempty graphs.
- R. M. Karp, "Reducibility among combinatorial problems", in R. E. Miller and J. W. Thatcher (eds.), *Complexity of Computer Computations*, Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9 (undirected HAMILTONIAN CIRCUIT is NP-complete).
