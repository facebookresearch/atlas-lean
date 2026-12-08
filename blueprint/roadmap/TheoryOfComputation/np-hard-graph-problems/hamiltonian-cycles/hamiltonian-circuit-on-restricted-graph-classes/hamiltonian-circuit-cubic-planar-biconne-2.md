# HAMILTONIAN CIRCUIT ON 2-CONNECTED CUBIC PLANAR GRAPHS is NP-complete

The decision problem HAMILTONIAN CIRCUIT ON 2-CONNECTED CUBIC PLANAR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT on 2-connected cubic planar graphs belongs to NP](hamiltonian-circuit-cubic-planar-biconne-2-2.md), and [SAT reduces to HAMILTONIAN CIRCUIT on 2-connected cubic planar graphs](sat-dec-poly-many-one-red-hamiltonian-ci-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN CIRCUIT ON 2-CONNECTED CUBIC PLANAR GRAPHS as a decision problem](hamiltonian-circuit-cubic-planar-biconne.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT on 2-connected cubic planar graphs belongs to NP](hamiltonian-circuit-cubic-planar-biconne-2-2.md)
- [SAT reduces to HAMILTONIAN CIRCUIT on 2-connected cubic planar graphs](sat-dec-poly-many-one-red-hamiltonian-ci-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey, D. S. Johnson and R. E. Tarjan, "The planar Hamiltonian circuit problem is NP-complete", SIAM Journal on Computing 5(4) (1976), 704-714, doi:10.1137/0205049 (abstract: "We consider the problem of determining whether a planar, cubic, triply-connected graph G has a Hamiltonian circuit. We show that this problem is NP-complete. Hence the Hamiltonian circuit problem for this class of graphs, or any larger class containing all such graphs, is probably computationally intractable.").
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT (the parent problem).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class "2-connected ∩ cubic ∩ planar" (gc_1183), problem Hamiltonian cycle: NP-complete, with the reference to Garey, Johnson and Tarjan (1976).
