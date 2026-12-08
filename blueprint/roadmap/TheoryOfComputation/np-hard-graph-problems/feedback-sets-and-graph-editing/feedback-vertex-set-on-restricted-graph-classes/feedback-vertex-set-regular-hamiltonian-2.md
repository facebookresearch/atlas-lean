# FEEDBACK VERTEX SET ON k-REGULAR HAMILTONIAN GRAPHS is NP-complete

For every natural number $k \ge 4$, the decision problem FEEDBACK VERTEX SET ON $k$-REGULAR HAMILTONIAN GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FEEDBACK VERTEX SET on `k`-regular Hamiltonian graphs belongs to NP for every fixed `k ≥ 4`](feedback-vertex-set-regular-hamiltonian-2-2.md), and [SAT reduces to FEEDBACK VERTEX SET on `k`-regular Hamiltonian graphs for every fixed `k ≥ 4`](sat-dec-poly-many-one-red-feedback-verte-11.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FEEDBACK VERTEX SET ON k-REGULAR HAMILTONIAN GRAPHS as a decision problem](feedback-vertex-set-regular-hamiltonian.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FEEDBACK VERTEX SET on `k`-regular Hamiltonian graphs belongs to NP for every fixed `k ≥ 4`](feedback-vertex-set-regular-hamiltonian-2-2.md)
- [SAT reduces to FEEDBACK VERTEX SET on `k`-regular Hamiltonian graphs for every fixed `k ≥ 4`](sat-dec-poly-many-one-red-feedback-verte-11.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. Cavallaro, *Hamiltonicity and the computational complexity of graph problems*, Bachelor thesis, Technische Universität Berlin (2019), https://fpt.akt.tu-berlin.de/publications/theses/BA-Cavallaro.pdf, Section 3.3, Theorem 3.29 (and Theorem 3.30 for `k = 5`, Theorem 3.5 for `k = 4`).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET (undirected version in the comment; the parent problem).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class "5-regular ∩ hamiltonian" (gc_1317), problem Feedback vertex set: NP-complete.
