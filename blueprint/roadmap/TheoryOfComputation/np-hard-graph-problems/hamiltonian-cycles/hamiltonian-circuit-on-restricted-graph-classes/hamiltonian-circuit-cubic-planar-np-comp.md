# HAMILTONIAN CIRCUIT ON PLANAR CUBIC GRAPHS is NP-complete

The decision problem HAMILTONIAN CIRCUIT ON PLANAR CUBIC GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT ON PLANAR CUBIC GRAPHS belongs to NP](hamiltonian-circuit-cubic-planar-mem-np.md), and [SAT reduces to HAMILTONIAN CIRCUIT ON PLANAR CUBIC GRAPHS](sat-dec-poly-many-one-red-hamiltonian-ci-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN CIRCUIT ON PLANAR CUBIC GRAPHS as a decision problem](hamiltonian-circuit-cubic-planar-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT ON PLANAR CUBIC GRAPHS belongs to NP](hamiltonian-circuit-cubic-planar-mem-np.md)
- [SAT reduces to HAMILTONIAN CIRCUIT ON PLANAR CUBIC GRAPHS](sat-dec-poly-many-one-red-hamiltonian-ci-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT, the problem restricted here.
- M. R. Garey, D. S. Johnson and R. E. Tarjan, "The planar Hamiltonian circuit problem is NP-complete", SIAM Journal on Computing 5 (1976), 704-714, doi:10.1137/0205049.
- C. Picouleau, "Complexity of the Hamiltonian cycle in regular graph problem", Theoretical Computer Science 131 (1994), 463-473, doi:10.1016/0304-3975(94)90185-6.
