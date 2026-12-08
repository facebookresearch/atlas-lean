# HAMILTONIAN CIRCUIT on circle graphs is NP-complete

The HAMILTONIAN CIRCUIT on circle graphs decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT on circle graphs belongs to NP](circle-graph-hamiltonian-circuit-mem-np.md), and [SAT reduces to HAMILTONIAN CIRCUIT on circle graphs](sat-dec-poly-many-one-red-circle-graph-h.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN CIRCUIT on circle graphs as a decision problem](circle-graph-hamiltonian-circuit-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT on circle graphs belongs to NP](circle-graph-hamiltonian-circuit-mem-np.md)
- [SAT reduces to HAMILTONIAN CIRCUIT on circle graphs](sat-dec-poly-many-one-red-circle-graph-h.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT.
- P. Damaschke, "The Hamiltonian circuit problem for circle graphs is NP-complete", Information Processing Letters 32 (1989), 1-2, doi:10.1016/0020-0190(89)90059-8.
