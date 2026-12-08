# HAMILTONIAN CIRCUIT ON GRAPHS OF GIRTH AT LEAST 9 is NP-complete

The decision problem HAMILTONIAN CIRCUIT ON GRAPHS OF GIRTH AT LEAST 9 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT on graphs of girth at least 9 belongs to NP](hamiltonian-circuit-girth-nine-mem-np.md), and [SAT reduces to HAMILTONIAN CIRCUIT on graphs of girth at least 9](sat-dec-poly-many-one-red-hamiltonian-ci-5.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN CIRCUIT ON GRAPHS OF GIRTH AT LEAST 9 as a decision problem](hamiltonian-circuit-girth-nine-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT on graphs of girth at least 9 belongs to NP](hamiltonian-circuit-girth-nine-mem-np.md)
- [SAT reduces to HAMILTONIAN CIRCUIT on graphs of girth at least 9](sat-dec-poly-many-one-red-hamiltonian-ci-5.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT.
- M. De Biasi, answer to "Polynomial problems in graph classes defined by forbidden induced cyclic subgraphs", Theoretical Computer Science Stack Exchange (2014), https://cstheory.stackexchange.com/a/24882 (Theorem: "for any `k ≥ 3`, the Hamiltonian cycle problem remains NP-complete even if the graph `G` does not contain cycles of length `≤ k`", by a gadget reduction from the planar directed case of Papadimitriou and Vazirani); ISGCI records the result for the class `girth >= 9` (`gc_1225`), citing this answer.
