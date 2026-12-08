# HAMILTONIAN CIRCUIT IN GRID GRAPHS is NP-complete

The decision problem HAMILTONIAN CIRCUIT IN GRID GRAPHS belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT IN GRID GRAPHS belongs to NP](grid-graph-hamiltonian-circuit-mem-np.md), and [SAT reduces to HAMILTONIAN CIRCUIT IN GRID GRAPHS](sat-dec-poly-many-one-red-grid-graph-ham.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN CIRCUIT IN GRID GRAPHS as a decision problem](grid-graph-hamiltonian-circuit-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT IN GRID GRAPHS belongs to NP](grid-graph-hamiltonian-circuit-mem-np.md)
- [SAT reduces to HAMILTONIAN CIRCUIT IN GRID GRAPHS](sat-dec-poly-many-one-red-grid-graph-ham.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Itai, C. H. Papadimitriou and J. L. Szwarcfiter, "Hamilton paths in grid graphs", SIAM Journal on Computing 11 (1982), 676-686, doi:10.1137/0211056.
