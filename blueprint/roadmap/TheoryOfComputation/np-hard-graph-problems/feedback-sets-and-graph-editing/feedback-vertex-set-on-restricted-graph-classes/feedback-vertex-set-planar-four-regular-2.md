# FEEDBACK VERTEX SET ON 4-REGULAR HAMILTONIAN PLANAR GRAPHS is NP-complete

The decision problem FEEDBACK VERTEX SET ON 4-REGULAR HAMILTONIAN PLANAR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FEEDBACK VERTEX SET on planar 4-regular Hamiltonian graphs belongs to NP](feedback-vertex-set-planar-four-regular-2-2.md), and [SAT reduces to FEEDBACK VERTEX SET on planar 4-regular Hamiltonian graphs](sat-dec-poly-many-one-red-feedback-verte-8.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FEEDBACK VERTEX SET ON 4-REGULAR HAMILTONIAN PLANAR GRAPHS as a decision problem](feedback-vertex-set-planar-four-regular.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FEEDBACK VERTEX SET on planar 4-regular Hamiltonian graphs belongs to NP](feedback-vertex-set-planar-four-regular-2-2.md)
- [SAT reduces to FEEDBACK VERTEX SET on planar 4-regular Hamiltonian graphs](sat-dec-poly-many-one-red-feedback-verte-8.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. Cavallaro, *Hamiltonicity and the computational complexity of graph problems*, Bachelor thesis, Technische Universität Berlin (2019), https://fpt.akt.tu-berlin.de/publications/theses/BA-Cavallaro.pdf, Theorem 3.5.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET (undirected version in the comment; the parent problem).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class "4-regular ∩ hamiltonian ∩ planar" (gc_1315), problem Feedback vertex set: NP-complete.
