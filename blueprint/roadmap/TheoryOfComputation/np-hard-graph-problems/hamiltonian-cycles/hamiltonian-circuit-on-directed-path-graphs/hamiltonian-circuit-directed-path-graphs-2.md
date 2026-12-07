# HAMILTONIAN CIRCUIT ON DIRECTED PATH GRAPHS is NP-complete

The decision problem HAMILTONIAN CIRCUIT ON DIRECTED PATH GRAPHS belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT ON DIRECTED PATH GRAPHS belongs to NP](hamiltonian-circuit-directed-path-graphs-2-2.md), and [SAT reduces to HAMILTONIAN CIRCUIT ON DIRECTED PATH GRAPHS](sat-dec-poly-many-one-red-hamiltonian-ci.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN CIRCUIT ON DIRECTED PATH GRAPHS as a decision problem](hamiltonian-circuit-directed-path-graphs.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT ON DIRECTED PATH GRAPHS belongs to NP](hamiltonian-circuit-directed-path-graphs-2-2.md)
- [SAT reduces to HAMILTONIAN CIRCUIT ON DIRECTED PATH GRAPHS](sat-dec-poly-many-one-red-hamiltonian-ci.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT, the problem restricted here.
- G. Narasimhan, "A note on the Hamiltonian circuit problem on directed path graphs", Information Processing Letters 32 (1989), 167-170, doi:10.1016/0020-0190(89)90038-0.
- C. L. Monma and V. K. Wei, "Intersection graphs of paths in a tree", Journal of Combinatorial Theory, Series B 41 (1986), 141-181, doi:10.1016/0095-8956(86)90042-1 (the class).
