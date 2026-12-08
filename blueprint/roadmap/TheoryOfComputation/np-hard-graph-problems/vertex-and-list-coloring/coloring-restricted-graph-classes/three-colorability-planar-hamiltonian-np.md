# 3-COLORABILITY OF PLANAR HAMILTONIAN GRAPHS is NP-complete

The decision problem 3-COLORABILITY OF PLANAR HAMILTONIAN GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3-COLORABILITY on planar Hamiltonian graphs belongs to NP](three-colorability-planar-hamiltonian-me.md), and [SAT reduces to 3-COLORABILITY on planar Hamiltonian graphs](sat-dec-poly-many-one-red-three-colorabi-5.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [3-COLORABILITY OF PLANAR HAMILTONIAN GRAPHS as a decision problem](three-colorability-planar-hamiltonian-de.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3-COLORABILITY on planar Hamiltonian graphs belongs to NP](three-colorability-planar-hamiltonian-me.md)
- [SAT reduces to 3-COLORABILITY on planar Hamiltonian graphs](sat-dec-poly-many-one-red-three-colorabi-5.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (the parent problem).
- D. Cavallaro, *Hamiltonicity and the computational complexity of graph problems*, Bachelor thesis, Technische Universität Berlin (2019), Theorem 4.5 and Lemma 4.6.
- D. P. Dailey, "Uniqueness of colorability and colorability of planar 4-regular graphs are NP-complete", Discrete Mathematics 30(3) (1980), 289-293, doi:10.1016/0012-365X(80)90236-8 (the source problem of Cavallaro's reduction).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class hamiltonian ∩ planar (gc_1294), problem 3-Colourability: NP-complete.
