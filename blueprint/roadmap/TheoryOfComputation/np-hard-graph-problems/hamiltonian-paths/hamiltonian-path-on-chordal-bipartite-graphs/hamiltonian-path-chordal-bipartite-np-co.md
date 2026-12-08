# HAMILTONIAN PATH on chordal bipartite graphs is NP-complete

The decision problem HAMILTONIAN PATH on chordal bipartite graphs belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN PATH on chordal bipartite graphs belongs to NP](hamiltonian-path-chordal-bipartite-mem-n.md), and [SAT reduces to HAMILTONIAN PATH on chordal bipartite graphs](sat-dec-poly-many-one-red-hamiltonian-pa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN PATH on chordal bipartite graphs as a decision problem](hamiltonian-path-chordal-bipartite-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN PATH on chordal bipartite graphs belongs to NP](hamiltonian-path-chordal-bipartite-mem-n.md)
- [SAT reduces to HAMILTONIAN PATH on chordal bipartite graphs](sat-dec-poly-many-one-red-hamiltonian-pa.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- H. Müller, "Hamiltonian circuits in chordal bipartite graphs", Discrete Mathematics 156 (1996), 291-298, doi:10.1016/0012-365X(95)00057-4 ("The main result of this paper is the NP-completeness of the HAMILTONIAN CIRCUIT problem for chordal bipartite graphs. ... On both classes the complexity of the HAMILTONIAN PATH problem coincides with the complexity of HAMILTONIAN CIRCUIT").
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT39] HAMILTONIAN PATH (the parent problem).
