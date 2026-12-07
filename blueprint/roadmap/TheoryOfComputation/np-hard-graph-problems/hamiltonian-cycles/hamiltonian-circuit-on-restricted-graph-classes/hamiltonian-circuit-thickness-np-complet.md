# HAMILTONIAN CIRCUIT ON GRAPHS OF THICKNESS AT MOST k is NP-complete

For every natural number $k \ge 1$, the decision problem HAMILTONIAN CIRCUIT ON GRAPHS OF THICKNESS AT MOST $k$ belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT on graphs of thickness at most `k` belongs to NP for every fixed `k ≥ 1`](hamiltonian-circuit-thickness-mem-np.md), and [SAT reduces to HAMILTONIAN CIRCUIT on graphs of thickness at most `k` for every fixed `k ≥ 1`](sat-dec-poly-many-one-red-hamiltonian-ci-12.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN CIRCUIT ON GRAPHS OF THICKNESS AT MOST k as a decision problem](hamiltonian-circuit-thickness-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT on graphs of thickness at most `k` belongs to NP for every fixed `k ≥ 1`](hamiltonian-circuit-thickness-mem-np.md)
- [SAT reduces to HAMILTONIAN CIRCUIT on graphs of thickness at most `k` for every fixed `k ≥ 1`](sat-dec-poly-many-one-red-hamiltonian-ci-12.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT, comment ("Remains NP-complete (1) if G is planar, cubic, 3-connected, and has no face with fewer than 5 edges [Garey, Johnson, and Tarjan, 1976a]").
- M. R. Garey, D. S. Johnson and R. E. Tarjan, "The planar Hamiltonian circuit problem is NP-complete", SIAM Journal on Computing 5(4) (1976), 704-714, doi:10.1137/0205049.
- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6(3) (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Section 3 (thickness-k graphs) and Table 1 (thickness-k graphs, HAMILTONIAN CIRCUIT: NP-complete, citing Garey and Johnson).
