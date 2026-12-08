# HAMILTONIAN CIRCUIT on strongly chordal split graphs is NP-complete

The decision problem HAMILTONIAN CIRCUIT on strongly chordal split graphs belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT on strongly chordal split graphs belongs to NP](hamiltonian-circuit-strongly-chordal-spl-2-2.md), and [SAT reduces to HAMILTONIAN CIRCUIT on strongly chordal split graphs](sat-dec-poly-many-one-red-hamiltonian-ci.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN CIRCUIT on strongly chordal split graphs as a decision problem](hamiltonian-circuit-strongly-chordal-spl.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT on strongly chordal split graphs belongs to NP](hamiltonian-circuit-strongly-chordal-spl-2-2.md)
- [SAT reduces to HAMILTONIAN CIRCUIT on strongly chordal split graphs](sat-dec-poly-many-one-red-hamiltonian-ci.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- H. Müller, "Hamiltonian circuits in chordal bipartite graphs", Discrete Mathematics 156 (1996), 291-298, doi:10.1016/0012-365X(95)00057-4.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT.
