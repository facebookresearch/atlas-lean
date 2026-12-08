# DIRECTED HAMILTONIAN PATH is NP-complete

The DIRECTED HAMILTONIAN PATH decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DIRECTED HAMILTONIAN PATH belongs to NP](directed-hamiltonian-path-mem-np.md), and [SAT reduces to DIRECTED HAMILTONIAN PATH](sat-dec-poly-many-one-red-directed-hamil.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DIRECTED HAMILTONIAN PATH as a decision problem](directed-hamiltonian-path-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DIRECTED HAMILTONIAN PATH belongs to NP](directed-hamiltonian-path-mem-np.md)
- [SAT reduces to DIRECTED HAMILTONIAN PATH](sat-dec-poly-many-one-red-directed-hamil.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT39] HAMILTONIAN PATH, comment ("Corresponding DIRECTED HAMILTONIAN PATH problem is also NP-complete"), and Section 3.1.4, p. 60 (undirected Hamiltonian problems transformed to their directed counterparts).
- R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer Computations* (R. E. Miller and J. W. Thatcher, eds.), Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9.
