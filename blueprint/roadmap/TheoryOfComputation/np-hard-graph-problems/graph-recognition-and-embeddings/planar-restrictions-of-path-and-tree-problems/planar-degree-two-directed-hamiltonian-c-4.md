# DIRECTED HAMILTONIAN CIRCUIT FOR PLANAR DIGRAPHS WITH IN- AND OUT-DEGREE AT MOST 2 is NP-complete

The decision problem DIRECTED HAMILTONIAN CIRCUIT FOR PLANAR DIGRAPHS WITH IN- AND OUT-DEGREE AT MOST 2 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DIRECTED HAMILTONIAN CIRCUIT (planar, in- and out-degree at most 2) belongs to NP](planar-degree-two-directed-hamiltonian-c-4-2.md), and [SAT reduces to DIRECTED HAMILTONIAN CIRCUIT (planar, in- and out-degree at most 2)](sat-dec-poly-many-one-red-planar-degree.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DIRECTED HAMILTONIAN CIRCUIT FOR PLANAR DIGRAPHS WITH IN- AND OUT-DEGREE AT MOST 2 as a decision problem](planar-degree-two-directed-hamiltonian-c-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DIRECTED HAMILTONIAN CIRCUIT (planar, in- and out-degree at most 2) belongs to NP](planar-degree-two-directed-hamiltonian-c-4-2.md)
- [SAT reduces to DIRECTED HAMILTONIAN CIRCUIT (planar, in- and out-degree at most 2)](sat-dec-poly-many-one-red-planar-degree.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT38] DIRECTED HAMILTONIAN CIRCUIT (comment: NP-complete for planar digraphs, citing Plesník's 1978 manuscript).
- J. Plesník, "The NP-completeness of the Hamiltonian cycle problem in planar digraphs with degree bound two", Information Processing Letters 8(4) (1979), 199-201, doi:10.1016/0020-0190(79)90023-1.
