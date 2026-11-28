# HAMILTONIAN PATH IN 4-REGULAR GRAPHS is NP-complete

The decision problem HAMILTONIAN PATH IN 4-REGULAR GRAPHS belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN PATH IN 4-REGULAR GRAPHS belongs to NP](four-regular-hamiltonian-path-mem-np.md), and [SAT reduces to HAMILTONIAN PATH IN 4-REGULAR GRAPHS](sat-dec-poly-many-one-red-four-regular-h.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN PATH IN 4-REGULAR GRAPHS as a decision problem](four-regular-hamiltonian-path-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN PATH IN 4-REGULAR GRAPHS belongs to NP](four-regular-hamiltonian-path-mem-np.md)
- [SAT reduces to HAMILTONIAN PATH IN 4-REGULAR GRAPHS](sat-dec-poly-many-one-red-four-regular-h.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT39] HAMILTONIAN PATH.
- C. Picouleau, "Complexity of the Hamiltonian cycle in regular graph problem", Theoretical Computer Science 131 (1994), 463-473, doi:10.1016/0304-3975(94)90185-6.
- ISGCI (Information System on Graph Classes and their Inclusions), class 4-regular (gc_1101), problem Hamiltonian path: NP-complete [Picouleau 1994].
