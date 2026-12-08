# HAMILTONIAN PATH on cubic bipartite planar graphs is NP-complete

The decision problem HAMILTONIAN PATH on cubic bipartite planar graphs belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN PATH on cubic bipartite planar graphs belongs to NP](hamiltonian-path-cubic-bipartite-planar-2-2.md), and [SAT reduces to HAMILTONIAN PATH on cubic bipartite planar graphs](sat-dec-poly-many-one-red-hamiltonian-pa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN PATH on cubic bipartite planar graphs as a decision problem](hamiltonian-path-cubic-bipartite-planar.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN PATH on cubic bipartite planar graphs belongs to NP](hamiltonian-path-cubic-bipartite-planar-2-2.md)
- [SAT reduces to HAMILTONIAN PATH on cubic bipartite planar graphs](sat-dec-poly-many-one-red-hamiltonian-pa.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Munaro, "On line graphs of subcubic triangle-free graphs", Discrete Mathematics 340 (2017), 1210-1226, doi:10.1016/j.disc.2017.01.006, Theorem 23 ("Hamiltonian Path is NP-complete even for planar cubic bipartite graphs").
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT39] HAMILTONIAN PATH (the parent problem).
