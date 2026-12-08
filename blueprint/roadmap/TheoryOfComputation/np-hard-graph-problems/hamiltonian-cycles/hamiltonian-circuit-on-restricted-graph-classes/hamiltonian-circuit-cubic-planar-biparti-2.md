# HAMILTONIAN CIRCUIT ON 2-CONNECTED CUBIC PLANAR BIPARTITE GRAPHS is NP-complete

The decision problem HAMILTONIAN CIRCUIT ON 2-CONNECTED CUBIC PLANAR BIPARTITE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT belongs to NP on 2-connected cubic planar bipartite graphs](hamiltonian-circuit-cubic-planar-biparti-2-2.md), and [SAT reduces to HAMILTONIAN CIRCUIT on 2-connected cubic planar bipartite graphs](sat-dec-poly-many-one-red-hamiltonian-ci-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN CIRCUIT ON 2-CONNECTED CUBIC PLANAR BIPARTITE GRAPHS as a decision problem](hamiltonian-circuit-cubic-planar-biparti.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT belongs to NP on 2-connected cubic planar bipartite graphs](hamiltonian-circuit-cubic-planar-biparti-2-2.md)
- [SAT reduces to HAMILTONIAN CIRCUIT on 2-connected cubic planar bipartite graphs](sat-dec-poly-many-one-red-hamiltonian-ci-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. Akiyama, T. Nishizeki and N. Saito, "NP-completeness of the Hamiltonian cycle problem for bipartite graphs", Journal of Information Processing 3(2) (1980), 73-76 (abstract: "We show that this problem is NP-complete for two classes of bipartite graphs: 2-connected cubic bipartite planar graphs; and 3-connected cubic bipartite graphs.").
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT (the parent problem).
