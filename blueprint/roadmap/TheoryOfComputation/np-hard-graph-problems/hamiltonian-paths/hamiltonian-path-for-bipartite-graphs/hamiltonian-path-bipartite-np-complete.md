# HAMILTONIAN PATH for bipartite graphs is NP-complete

The decision problem HAMILTONIAN PATH for bipartite graphs belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN PATH for bipartite graphs belongs to NP](hamiltonian-path-bipartite-mem-np.md), and [SAT reduces to HAMILTONIAN PATH for bipartite graphs](sat-dec-poly-many-one-red-hamiltonian-pa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN PATH for bipartite graphs as a decision problem](hamiltonian-path-bipartite-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN PATH for bipartite graphs belongs to NP](hamiltonian-path-bipartite-mem-np.md)
- [SAT reduces to HAMILTONIAN PATH for bipartite graphs](sat-dec-poly-many-one-red-hamiltonian-pa.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT39] HAMILTONIAN PATH, p. 199 (comment: "Remains NP-complete under restrictions (1) and (2) for HAMILTONIAN CIRCUIT", where restriction (2) of [GT37] is "if G is bipartite [Krishnamoorthy, 1975]").
- M. S. Krishnamoorthy, "An NP-hard problem in bipartite graphs", SIGACT News 7 (1975), 26, doi:10.1145/990518.990521.
- A. Itai, C. H. Papadimitriou and J. L. Szwarcfiter, "Hamilton paths in grid graphs", SIAM Journal on Computing 11 (1982), 676-686, doi:10.1137/0211056.
