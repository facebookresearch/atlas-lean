# HAMILTONIAN PATH IN GRID GRAPHS is NP-complete

The decision problem HAMILTONIAN PATH IN GRID GRAPHS belongs to NP, and every decision problem
in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN PATH IN GRID GRAPHS belongs to NP](grid-graph-hamiltonian-path-mem-np.md), and [SAT reduces to HAMILTONIAN PATH IN GRID GRAPHS](sat-dec-poly-many-one-red-grid-graph-ham.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN PATH IN GRID GRAPHS as a decision problem](grid-graph-hamiltonian-path-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN PATH IN GRID GRAPHS belongs to NP](grid-graph-hamiltonian-path-mem-np.md)
- [SAT reduces to HAMILTONIAN PATH IN GRID GRAPHS](sat-dec-poly-many-one-red-grid-graph-ham.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Itai, C. H. Papadimitriou and J. L. Szwarcfiter, "Hamilton paths in grid graphs", SIAM Journal on Computing 11 (1982), 676-686, doi:10.1137/0211056.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT39] HAMILTONIAN PATH (the parent problem).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_1057` (grid graph), problem Hamiltonian path: NP-complete (Itai, Papadimitriou and Szwarcfiter 1982).
