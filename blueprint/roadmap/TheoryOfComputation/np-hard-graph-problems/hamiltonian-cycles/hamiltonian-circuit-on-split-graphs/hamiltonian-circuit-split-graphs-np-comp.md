# HAMILTONIAN CIRCUIT on split graphs is NP-complete

The decision problem HAMILTONIAN CIRCUIT on split graphs belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT on split graphs belongs to NP](hamiltonian-circuit-split-graphs-mem-np.md), and [SAT reduces to HAMILTONIAN CIRCUIT on split graphs](sat-dec-poly-many-one-red-hamiltonian-ci.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN CIRCUIT on split graphs as a decision problem](hamiltonian-circuit-split-graphs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT on split graphs belongs to NP](hamiltonian-circuit-split-graphs-mem-np.md)
- [SAT reduces to HAMILTONIAN CIRCUIT on split graphs](sat-dec-poly-many-one-red-hamiltonian-ci.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT.
- H. Müller, "Hamiltonian circuits in chordal bipartite graphs", Discrete Mathematics 156 (1996), 291-298, doi:10.1016/0012-365X(95)00057-4 (NP-complete already for strongly chordal split graphs).
- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 6 (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (split graphs: NP-complete, citing C. J. Colbourn and L. K. Stewart, "Dominating cycles in series-parallel graphs", Ars Combinatoria 19A (1985), 107-112).
