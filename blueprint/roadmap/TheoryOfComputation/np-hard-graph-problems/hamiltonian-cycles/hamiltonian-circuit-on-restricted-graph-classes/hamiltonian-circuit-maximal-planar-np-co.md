# HAMILTONIAN CIRCUIT ON MAXIMAL PLANAR GRAPHS is NP-complete

The decision problem HAMILTONIAN CIRCUIT ON MAXIMAL PLANAR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT on maximal planar graphs belongs to NP](hamiltonian-circuit-maximal-planar-mem-n.md), and [SAT reduces to HAMILTONIAN CIRCUIT on maximal planar graphs](sat-dec-poly-many-one-red-hamiltonian-ci-8.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN CIRCUIT ON MAXIMAL PLANAR GRAPHS as a decision problem](hamiltonian-circuit-maximal-planar-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT on maximal planar graphs belongs to NP](hamiltonian-circuit-maximal-planar-mem-n.md)
- [SAT reduces to HAMILTONIAN CIRCUIT on maximal planar graphs](sat-dec-poly-many-one-red-hamiltonian-ci-8.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Wigderson, "The complexity of the Hamiltonian circuit problem for maximal planar graphs", Technical Report 298, EECS Department, Princeton University (1982); the result is recorded by C. Chen, "Any maximal planar graph with only one separating triangle is Hamiltonian", Journal of Combinatorial Optimization 7(1) (2003), 79-86, doi:10.1023/A:1021998507140 (abstract: "Chvátal and Wigderson had independently shown that the problem of determining whether a maximal planar graph is hamiltonian is NP-complete"), and by F. R. K. Chung, F. T. Leighton and A. L. Rosenberg, "Embedding graphs in books: a layout problem with applications to VLSI design", SIAM Journal on Algebraic and Discrete Methods 8 (1987), 33-58, doi:10.1137/0608002.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT.
